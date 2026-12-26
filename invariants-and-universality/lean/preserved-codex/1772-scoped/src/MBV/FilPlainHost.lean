import MBV.FilFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Plain
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {P : Type u} [Preorder P] {ρ k : Cardinal.{u}}
local notation "I" => CardTail ρ k true
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B

abbrev Slot (i : I) := DeltaCount.Stage (entry i)

theorem slot_nonempty (i : I) : Nonempty (Slot i) :=
  mk_ne_zero_iff.mp ((mk_ord_toType _).trans_ne (aleph0_pos.trans_le (aleph0_le_aleph _)).ne')

/-- The two final indices code the vector of injections from earlier entries
and the vector of preimages for later entries. -/
abbrev Label (i : I) := Slot i × DegCode ρ × Slot i × Slot i
abbrev Point (ρ k : Cardinal.{u}) := Σ i : CardTail ρ k true, Label i

theorem through {α : Ordinal.{u}} (he : ℵ_ α = ρ) (hi : α.card + ℵ₀ < k)
    (b : Cardinal.{u}) (hb : k ≤ b) :
    #{x : Point ρ k | entry x.1 ≤ b} ≤ b := by
  let J := {i : I // entry i ≤ b}
  let S := Σ i : J, Label i.val
  have h : α.card + ℵ₀ ≤ b := hi.le.trans hb
  have infb : ℵ₀ ≤ b := (self_le_add_left _ _).trans h
  have mul {a c : Cardinal.{u}} (ha : a ≤ b) (hc : c ≤ b) : a * c ≤ b :=
    (mul_le_mul' ha hc).trans_eq ((mul_eq_max infb infb).trans (max_self _))
  have hJ : #J ≤ b := (mk_le_of_injective (Subtype.val_injective (p := fun i : I =>
    entry i ≤ b))).trans ((tail_size he).trans h)
  have small (i : J) : #(Label i.val) ≤ b := by
    have sl : #(Slot i.val) ≤ b := (mk_ord_toType _).trans_le i.property
    simp only [Label,mk_prod,Cardinal.lift_id]
    exact mul sl (mul ((deg_size he).trans h) (mul sl sl))
  have hS : #S ≤ b := by
    unfold S
    rw [mk_sigma]
    exact (Cardinal.sum_le_mk_mul_iSup _).trans (mul hJ (ciSup_le' small))
  let f (x : {x : Point ρ k // entry x.1 ≤ b}) : S := ⟨⟨x.val.1,x.property⟩,x.val.2⟩
  have inj : Function.Injective f := fun _ _ eq =>
    Subtype.ext (congrArg (fun w : S => (⟨w.1.val,w.2⟩ : Point ρ k)) eq)
  exact (mk_le_of_injective inj).trans hS

/-- The receiver tuple and both kinds of lookup tables are fixed before the guest. -/
structure Data (P : Type u) [Preorder P] (ρ k : Cardinal.{u}) where
  U : CardTail ρ k true → Name (PosetRO P)
  universal : ∀ i, UniversalName (ordLabel (entry i).ord) (U i)
  vectors : ∀ i : CardTail ρ k true, VectorBank P (CardTail ρ k true) (entry i)
  e : ∀ i j : CardTail ρ k true, entry i < entry j → Slot j → Slot i → Slot j → PosetRO P
  bank : ∀ i j h, AddressBank (e i j h)

theorem prepare {α : Ordinal.{u}} (he : ℵ_ α = ρ) (hi : α.card + ℵ₀ < k)
    (mt : MenuTail P ρ (α.card + ℵ₀) k)
    (hu : ∀ i : I, ∃ H : N, UniversalName (ordLabel (entry i).ord) H) :
    Nonempty (Data P ρ k) := by
  choose U universal using hu
  have banks (i j : I) (h : entry i < entry j) :
      ∃ e : Slot j → Slot i → Slot j → B, AddressBank e :=
    (mt _ j.property.1 j.property.2.1 (j.property.2.2 rfl)).2.1.2
      (entry i) (hi.le.trans i.property.1) h
  choose e bank using banks
  have roster (i : I) : Nonempty (VectorBank P I (entry i)) :=
    vector_bank (aleph0_le_aleph _) ((mt _ i.property.1 i.property.2.1 (i.property.2.2 rfl)).2.2
      I (Slot i) (tail_size he) (mk_ord_toType _).le (slot_nonempty i))
  exact ⟨⟨U,universal,fun i => Classical.choice (roster i),e,bank⟩⟩

namespace Data
variable (D : Data P ρ k)

/-- Read the injection stored by the later point at the earlier entry,
then the preimage stored by the earlier point at the later entry. -/
def cross {i j : I} (h : entry i < entry j) (x : Label i) (y : Label j) : B :=
  ⨆ a, (D.vectors j).table y.2.2.1 i a ⊓
    ⨆ p, (D.vectors i).table x.2.2.2 j p ⊓
      ⨆ w, D.e i j h a p w ⊓ entryBit (entry j) (D.U j) w y.1

def gated {i j : I} (h : entry i < entry j) (x : Label i) (y : Label j) : B :=
  if degValue x.2.1 < entry j then ⊥ else D.cross h x y

def bit (x y : Point ρ k) : B :=
  if h : entry x.1 < entry y.1 then D.gated h x.2 y.2
  else if h : entry y.1 < entry x.1 then D.gated h y.2 x.2
  else if h : x.1 = y.1 then entryBit (entry y.1) (D.U y.1) (h ▸ x.2.1 : Slot y.1) y.2.1
  else ⊥

theorem same (i : I) (x y : Label i) :
    D.bit ⟨i,x⟩ ⟨i,y⟩ = entryBit (entry i) (D.U i) x.1 y.1 := by
  simp [bit]

theorem earlier {i j : I} (h : entry i < entry j) (x : Label i) (y : Label j) :
    D.bit ⟨i,x⟩ ⟨j,y⟩ = D.gated h x y := by
  simp only [bit,dite_eq_left h]

theorem symm (x y : Point ρ k) : D.bit x y = D.bit y x := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  rcases lt_trichotomy (entry i) (entry j) with h|h|h
  · simp only [bit,dite_eq_left h,dite_eq_right h.not_gt]
  · have e : i = j := Subtype.ext (Ordinal.ToType.mk.symm.injective
      (Subtype.ext (Cardinal.aleph.injective h)))
    subst j
    rw [D.same,D.same]
    simpa only [top_inf_eq,entryBit] using (D.universal i).1.symm x.1 y.1
  · simp only [bit,dite_eq_left h,dite_eq_right h.not_gt]

def host {α : Ordinal.{u}} (he : ℵ_ α = ρ) (hi : α.card + ℵ₀ < k) :
    FirstHost P ρ k (Point ρ k) where
  node x := x.1
  deg x := x.2.2.1
  graph := ⟨D.bit,D.symm,by
    rintro ⟨i,x⟩
    rw [D.same]
    simpa only [top_inf_eq,entryBit] using (D.universal i).1.loopless x.1⟩
  small := through he hi
  high := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h hd
    exact (D.earlier h x y).trans (ite_eq_left hd)

#print axioms same
#print axioms earlier
#print axioms symm
#print axioms host
end Data
#print axioms through
#print axioms prepare
#print axioms slot_nonempty
end MixedBV.Plain
end
