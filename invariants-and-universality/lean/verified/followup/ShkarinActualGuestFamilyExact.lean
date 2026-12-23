module
public import ShkarinFreeGuestExact

@[expose] public section
open scoped Classical Cardinal Topology
open Cardinal
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure ShkarinCore where
  index : ℕ ↪ ShkarinGood
  rational : ℕ → ℚ
  bit : ℕ → ZMod 2
  dense : DenseRange (fun n => (((shkarinBasis (index n).val + (rational n : ℝ) : ℝ) : UnitAddCircle),bit n))

theorem shkarinCore_exists : Nonempty ShkarinCore := by
  let _ : SecondCountableTopology ShkarinAmbient := shkarinAmbient_secondCountable
  let _ : Infinite ShkarinGood :=
    Cardinal.infinite_iff.mpr (shkarinGood_card.symm ▸ Cardinal.aleph0_le_continuum)
  let i : ℕ ↪ ShkarinGood := Infinite.natEmbedding _
  obtain ⟨U,hU⟩ := TopologicalSpace.exists_seq_basis ShkarinAmbient
  have hE (n : ℕ) : ∃ a : ℚ, ∃ b : ZMod 2, (U n).Nonempty →
      (((shkarinBasis (i n).val + (a : ℝ) : ℝ) : UnitAddCircle),b) ∈ U n := by
    by_cases h : (U n).Nonempty
    · obtain ⟨a,b,hab⟩ := shkarin_choose_rational_in_open _ (hU.isOpen ⟨n,rfl⟩) h
      exact ⟨a,b,fun _ => hab⟩
    · exact ⟨0,0,fun hn => False.elim (h hn)⟩
  choose q b hq using hE
  refine ⟨⟨i,q,b,?_⟩⟩
  apply dense_iff_inter_open.mpr
  intro S hS hNE
  obtain ⟨x,hx⟩ := hNE
  obtain ⟨_,⟨n,rfl⟩,hn,hSub⟩ := hU.exists_subset_of_mem_open hx hS
  exact ⟨_, hSub (hq n ⟨x,hn⟩),⟨n,rfl⟩⟩

def ShkarinCore.tail (C : ShkarinCore) := (Set.range C.index)ᶜ
abbrev ShkarinCore.Param (C : ShkarinCore) := C.tail → ZMod 2

def ShkarinCore.shift (C : ShkarinCore) (i : ShkarinGood) : ℚ :=
  if h : i ∈ Set.range C.index then C.rational h.choose else 0

def ShkarinCore.bits (C : ShkarinCore) (b : C.Param) (i : ShkarinGood) : ZMod 2 :=
  if h : i ∈ Set.range C.index then C.bit h.choose else b ⟨i,h⟩

theorem ShkarinCore.shift_at (C : ShkarinCore) (n : ℕ) : C.shift (C.index n) = C.rational n := by
  have h : C.index n ∈ Set.range C.index := ⟨n,rfl⟩
  rw [shift,dite_eq_left h,C.index.injective h.choose_spec]

theorem ShkarinCore.bits_at (C : ShkarinCore) (b : C.Param) (n : ℕ) :
    C.bits b (C.index n) = C.bit n := by
  have h : C.index n ∈ Set.range C.index := ⟨n,rfl⟩
  rw [bits,dite_eq_left h,C.index.injective h.choose_spec]

theorem ShkarinCore.bits_tail (C : ShkarinCore) (b : C.Param) (i : C.tail) :
    C.bits b i.val = b i := dite_eq_right i.property

def ShkarinCore.denseRaw (C : ShkarinCore) (n : ℕ) : ShkarinAmbient :=
  (((shkarinBasis (C.index n).val + (C.rational n : ℝ) : ℝ) : UnitAddCircle),C.bit n)

abbrev ShkarinCore.denseCore (C : ShkarinCore) : Set (Multiplicative ShkarinAmbient) :=
  Set.range C.denseRaw

abbrev ShkarinCore.addGuest (C : ShkarinCore) (b : C.Param) :=
  shkCircleGuest C.shift (C.bits b)

abbrev ShkarinCore.mulGuest (C : ShkarinCore) (b : C.Param) :=
  (C.addGuest b).toSubgroup

theorem ShkarinCore.core_in_guest (C : ShkarinCore) (b : C.Param) :
    C.denseCore ⊆ C.mulGuest b := by
  rintro _ ⟨n,rfl⟩
  change C.denseRaw n ∈ C.addGuest b
  have h := shkCircleGenerator_mem C.shift (C.bits b) (C.index n)
  simpa only [shkCircleGenerator,C.shift_at,C.bits_at,ShkarinCore.denseRaw] using h

theorem ShkarinCore.guest_dense (C : ShkarinCore) (b : C.Param) : Dense (C.addGuest b : Set ShkarinAmbient) :=
  (show Dense (Set.range C.denseRaw) from C.dense).mono (C.core_in_guest b)

theorem ShkarinCore.tail_card (C : ShkarinCore) : Cardinal.mk C.tail = 𝔠 := by
  let _ : Infinite ShkarinGood :=
    Cardinal.infinite_iff.mpr (shkarinGood_card.symm ▸ Cardinal.aleph0_le_continuum)
  unfold tail
  rw [Cardinal.mk_compl_of_infinite,shkarinGood_card]
  rw [Cardinal.mk_range_eq _ C.index.injective,Cardinal.mk_nat,shkarinGood_card]
  exact Cardinal.aleph0_lt_continuum

theorem ShkarinCore.param_card (C : ShkarinCore) : Cardinal.mk C.Param = 2 ^ 𝔠 := by
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,C.tail_card]
  have h : Cardinal.mk (ZMod 2) = 2 := by simp [Cardinal.mk_fintype,ZMod.card]
  rw [h]

theorem ShkarinCore.different_double (C : ShkarinCore) {b d : C.Param} (h : b ≠ d) :
    ∃ (x : C.mulGuest b) (y : C.mulGuest d), x.val ≠ y.val ∧ (x^2).val = (y^2).val := by
  classical
  have h' : ∃ i, b i ≠ d i := Function.ne_iff.mp h
  obtain ⟨i,hi⟩ := h'
  let x : C.mulGuest b :=
    ⟨shkCircleGenerator C.shift (C.bits b) i.val,shkCircleGenerator_mem C.shift (C.bits b) i.val⟩
  let y : C.mulGuest d :=
    ⟨shkCircleGenerator C.shift (C.bits d) i.val,shkCircleGenerator_mem C.shift (C.bits d) i.val⟩
  refine ⟨x,y,?_,?_⟩
  · intro he
    have hb : C.bits b i.val = C.bits d i.val := congrArg Prod.snd he
    exact hi ((C.bits_tail b i).symm.trans (hb.trans (C.bits_tail d i)))
  · change (2 : ℕ) • x.val.toAdd = (2 : ℕ) • y.val.toAdd
    apply Prod.ext
    · rfl
    · change (2 : ℕ) • C.bits b i.val = (2 : ℕ) • C.bits d i.val
      simp [nsmul_eq_mul,show (2 : ZMod 2) = 0 by decide]

#print axioms ShkarinCore.guest_dense
#print axioms ShkarinCore.different_double
end
end IU.Root.Ch17.JointGroups
