module
public import JointGroupsBoundedPairingExact

@[expose] public section
open scoped Cardinal commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def EvalCyclic {D : Type u} [AddCommGroup D] {n : ℕ} (hD : ∀ x : D, n • x = 0) :
    D →+ IntCyclic n →+ D where
  toFun x := cyclicLinear x (show (n : ℤ) • x = 0 by rw [natCast_zsmul]; exact hD x)
  map_zero' := by
    apply cyclicHom_ext
    rw [cyclicLinear_one,AddMonoidHom.zero_apply]
  map_add' := by
    intro x y
    apply cyclicHom_ext
    rw [AddMonoidHom.add_apply,cyclicLinear_one,cyclicLinear_one,cyclicLinear_one]

theorem evalCyclic_one {D : Type u} [AddCommGroup D] {n : ℕ} (hD : ∀ x : D, n • x = 0) (x : D) :
    EvalCyclic hD x (intCyclicOne n) = x := by
  let h : (n : ℤ) • x = 0 := by rw [natCast_zsmul]; exact hD x
  change cyclicLinear x h (intCyclicOne n) = x
  exact cyclicLinear_one x h

abbrev PadCyclic (n : ℕ) := ULift.{u} (IntCyclic n)

def padDown (n : ℕ) : PadCyclic.{u} n →+ IntCyclic n where
  toFun := ULift.down
  map_zero' := rfl
  map_add' _ _ := rfl

def EvalPadCyclic {D : Type u} [AddCommGroup D] {n : ℕ} (hD : ∀ x : D, n • x = 0) :
    D →+ PadCyclic.{u} n →+ D where
  toFun x := (EvalCyclic hD x).comp (padDown n)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

section Padding
variable {L R D : Type u} [AddCommGroup L] [AddCommGroup R] [AddCommGroup D]
variable {n : ℕ} (hD : ∀ x : D, n • x = 0) (T : L →+ R →+ D)

def paddedForm : (L × D) →+ (R × PadCyclic.{u} n) →+ D :=
  formPullback (AddMonoidHom.fst L D) (AddMonoidHom.fst R (PadCyclic.{u} n)) T +
  formPullback (AddMonoidHom.snd L D) (AddMonoidHom.snd R (PadCyclic.{u} n)) (EvalPadCyclic hD)

abbrev PaddedGroup := PairingGroup (paddedForm hD T)

theorem paddedForm_plain (x : L) (y : R) : paddedForm hD T (x,0) (y,0) = T x y := by
  change T x y + EvalPadCyclic hD 0 0 = _
  simp

theorem paddedForm_color (d : D) : paddedForm hD T (0,d) (0,⟨intCyclicOne n⟩) = d := by
  change T 0 0 + EvalPadCyclic hD d ⟨intCyclicOne n⟩ = _
  rw [map_zero,zero_add]
  exact evalCyclic_one hD d

theorem paddedCenter_derived (d : Multiplicative D) :
    PairingGroup.centerEmbedding (paddedForm hD T) d ∈ commutator (PaddedGroup hD T) := by
  let l := Multiplicative.ofAdd ((0,d.toAdd) : L × D)
  let r := Multiplicative.ofAdd ((0,⟨intCyclicOne n⟩) : R × PadCyclic.{u} n)
  have h : ⁅PairingGroup.row (paddedForm hD T) l,PairingGroup.col (paddedForm hD T) r⁆ ∈
      commutator (PaddedGroup hD T) := (commutatorUnit _ _).property
  rw [PairingGroup.row_col_commutator,paddedForm_color] at h
  exact h

theorem paddedGroup_derived_killed : ExponentDivides n (commutator (PaddedGroup hD T)) := by
  intro x
  obtain ⟨d,hd⟩ := PairingGroup.commutator_le_centerEmbedding (t:=paddedForm hD T) x.property
  apply Subtype.ext
  change x.val ^ n = 1
  have hk : d ^ n = 1 := hD d.toAdd
  rw [← hd,← map_pow,hk,map_one]

theorem paddedGroup_exponent {e : ℕ} (hL : ∀ x : L, n • x = 0) (hR : ∀ x : R, n • x = 0)
    (he : n ∣ e) (hc : n ∣ e.choose 2) : ExponentDivides e (PaddedGroup hD T) := by
  intro g
  apply PairingGroup.extensionality
  · rw [PairingGroup.pow_left]
    exact Prod.ext (nsmul_zero_of_dvd (hL g.left.1) he) (nsmul_zero_of_dvd (hD g.left.2) he)
  · rw [PairingGroup.pow_right]
    exact Prod.ext (nsmul_zero_of_dvd (hR g.right.1) he) (nsmul_zero_of_dvd (ULift.ext (intCyclic_nsmul n g.right.2.down)) he)
  · rw [PairingGroup.pow_center,nsmul_zero_of_dvd (hD g.center) he,nsmul_zero_of_dvd (hD _) hc,zero_add]
    rfl

theorem paddedGroup_size {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (cL : Cardinal.mk L ≤ a) (cR : Cardinal.mk R ≤ a) (cD : Cardinal.mk D ≤ a) :
    Cardinal.mk (PaddedGroup hD T) ≤ a := by
  let P := PadCyclic.{u} n
  have hJ : Cardinal.mk P ≤ a := by
    have h : Countable (IntCyclic n) := (QuotientAddGroup.mk'_surjective _).countable
    have h' : Countable P := Countable.of_equiv _ Equiv.ulift.symm
    exact Cardinal.mk_le_aleph0.trans ha
  let f : PaddedGroup hD T ≃ ((L × D) × (R × P)) × D :=
    ⟨fun x => ((x.left,x.right),x.center),
      fun x => ⟨x.1.1,x.1.2,x.2⟩,fun _ => rfl,fun _ => rfl⟩
  simp only [Cardinal.mk_congr f,Cardinal.mk_prod,Cardinal.lift_id]
  exact (mul_le_mul' ((mul_le_mul' ((mul_le_mul' cL cD).trans_eq (Cardinal.mul_eq_self ha))
    ((mul_le_mul' cR hJ).trans_eq (Cardinal.mul_eq_self ha))).trans_eq (Cardinal.mul_eq_self ha))
    cD).trans_eq (Cardinal.mul_eq_self ha)
end Padding

#print axioms paddedCenter_derived
#print axioms paddedGroup_exponent
end
end IU.Root.Ch17.JointGroups
