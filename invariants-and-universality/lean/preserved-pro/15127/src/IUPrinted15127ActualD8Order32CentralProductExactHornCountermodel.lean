import IUPrinted15127ActualD8ExactElevenMaskHornPositiveArm
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Center

/-! The literal negative finite arm of printed §15.12.7.
The target is the actual central quotient (D₈ × D₈)/〈(z,z)〉,
with order 32. The explicit violating masks are the printed ones. -/

namespace InvariantsUniversality.OneHornD8

def d8CentralInvolution : ActualD8 := d8CentralBit true

def d8DiagonalGenerator : ActualD8×ActualD8 :=
  (d8CentralInvolution,d8CentralInvolution)

def actualD8DiagonalCentralSubgroup : Subgroup (ActualD8×ActualD8) where
  carrier := {w | w=1 ∨ w=d8DiagonalGenerator}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl
    · simpa only [one_mul] using hb
    · rcases hb with rfl | rfl
      · exact Or.inr (mul_one _)
      · exact Or.inl (by decide : d8DiagonalGenerator*d8DiagonalGenerator=1)
  inv_mem' := by
    intro a ha
    rcases ha with rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr (by decide : d8DiagonalGenerator⁻¹=d8DiagonalGenerator)

private theorem diagonal_commutes :
    ∀ x : ActualD8×ActualD8,x*d8DiagonalGenerator=d8DiagonalGenerator*x := by
  decide

instance actualD8DiagonalCentralSubgroup_normal : actualD8DiagonalCentralSubgroup.Normal :=
  Subgroup.normal_of_le_center (by
    intro a ha
    rcases ha with rfl | rfl
    · exact (Subgroup.center _).one_mem
    · exact Subgroup.mem_center_iff.mpr diagonal_commutes)

def actualD8DiagonalSubgroupEquivBool : Bool ≃ actualD8DiagonalCentralSubgroup where
  toFun b := if b then ⟨d8DiagonalGenerator,Or.inr rfl⟩ else ⟨1,Or.inl rfl⟩
  invFun w := decide (w.val=d8DiagonalGenerator)
  left_inv b := by cases b <;> decide
  right_inv w := by
    obtain ⟨w,hw⟩ := w
    rcases hw with rfl | rfl <;> rfl

theorem actualD8_diagonal_subgroup_order : Nat.card actualD8DiagonalCentralSubgroup=2 := by
  rw [← Nat.card_congr actualD8DiagonalSubgroupEquivBool,Nat.card_eq_fintype_card,
    Fintype.card_bool]

abbrev ActualD8CentralProduct :=
  (ActualD8×ActualD8) ⧸ actualD8DiagonalCentralSubgroup

theorem actualD8_central_product_order : Nat.card ActualD8CentralProduct=32 := by
  calc
    Nat.card ActualD8CentralProduct = actualD8DiagonalCentralSubgroup.index :=
      actualD8DiagonalCentralSubgroup.index_eq_card.symm
    _ = Nat.card (ActualD8×ActualD8) / Nat.card actualD8DiagonalCentralSubgroup :=
      actualD8DiagonalCentralSubgroup.index_eq_card_div
    _ = 32 := by rw [Nat.card_prod,DihedralGroup.nat_card,actualD8_diagonal_subgroup_order] <;> decide

def centralProductMap : (ActualD8×ActualD8) →* ActualD8CentralProduct :=
  QuotientGroup.mk' actualD8DiagonalCentralSubgroup

def positiveFactorZ : ActualD8×ActualD8 := (d8CentralInvolution,1)
def negativeFactorZ : ActualD8×ActualD8 := (1,d8CentralInvolution)

theorem centralProduct_agrees_on_central_involutions :
    centralProductMap positiveFactorZ=centralProductMap negativeFactorZ := by
  change QuotientGroup.mk' actualD8DiagonalCentralSubgroup positiveFactorZ =
    QuotientGroup.mk' actualD8DiagonalCentralSubgroup negativeFactorZ
  apply (QuotientGroup.mk'_eq_mk' (N:=actualD8DiagonalCentralSubgroup)).mpr
  exact ⟨d8DiagonalGenerator,Or.inr rfl,by decide⟩

theorem centralProduct_central_involution_ne_one :
    centralProductMap positiveFactorZ≠1 := by
  intro h
  have he : centralProductMap 1=centralProductMap positiveFactorZ :=
    (map_one centralProductMap).trans h.symm
  change QuotientGroup.mk' actualD8DiagonalCentralSubgroup 1 =
    QuotientGroup.mk' actualD8DiagonalCentralSubgroup positiveFactorZ at he
  obtain ⟨a,ha,heq⟩ := (QuotientGroup.mk'_eq_mk' (N:=actualD8DiagonalCentralSubgroup)).mp he
  have heq' : a=positiveFactorZ := by simpa only [one_mul] using heq
  rcases ha with h₁ | hz
  · exact (by decide : positiveFactorZ≠1) (heq'.symm.trans h₁)
  · exact (by decide : positiveFactorZ≠d8DiagonalGenerator) (heq'.symm.trans hz)

def firstRefA : ActualD8×ActualD8 := (DihedralGroup.sr 0,1)
def firstRefB : ActualD8×ActualD8 := (DihedralGroup.sr 1,1)
def secondRefC : ActualD8×ActualD8 := (1,DihedralGroup.sr 0)
def secondRefD : ActualD8×ActualD8 := (1,DihedralGroup.sr 1)

abbrev cpA := centralProductMap firstRefA
abbrev cpB := centralProductMap firstRefB
abbrev cpC := centralProductMap secondRefC
abbrev cpD := centralProductMap secondRefD

private theorem commutator_map {G H : Type*} [Group G] [Group H] (f : G→*H) (a b : G) :
    commutator (f a) (f b)=f (commutator a b) := by
  simp [commutator]

private theorem first_factor_commutator : commutator cpA cpB=centralProductMap positiveFactorZ :=
  (commutator_map centralProductMap firstRefA firstRefB).trans
    (congrArg centralProductMap (by decide : commutator firstRefA firstRefB=positiveFactorZ))

private theorem second_factor_commutator : commutator cpC cpD=centralProductMap negativeFactorZ :=
  (commutator_map centralProductMap secondRefC secondRefD).trans
    (congrArg centralProductMap (by decide : commutator secondRefC secondRefD=negativeFactorZ))

private theorem cross_CA : commutator cpC cpA=1 :=
  (commutator_map centralProductMap secondRefC firstRefA).trans
    ((congrArg centralProductMap (by decide : commutator secondRefC firstRefA=1)).trans (map_one _))

private theorem cross_CB : commutator cpC cpB=1 :=
  (commutator_map centralProductMap secondRefC firstRefB).trans
    ((congrArg centralProductMap (by decide : commutator secondRefC firstRefB=1)).trans (map_one _))

private theorem cross_DB : commutator cpD cpB=1 :=
  (commutator_map centralProductMap secondRefD firstRefB).trans
    ((congrArg centralProductMap (by decide : commutator secondRefD firstRefB=1)).trans (map_one _))

private theorem cross_AD : commutator cpA cpD=1 :=
  (commutator_map centralProductMap firstRefA secondRefD).trans
    ((congrArg centralProductMap (by decide : commutator firstRefA secondRefD=1)).trans (map_one _))

private theorem comm_one_left {G : Type*} [Group G] (x : G) : commutator 1 x=1 := by
  simp [commutator]

private theorem comm_one_right {G : Type*} [Group G] (x : G) : commutator x 1=1 := by
  simp [commutator]

private theorem comm_self {G : Type*} [Group G] (x : G) : commutator x x=1 := by
  unfold commutator
  rw [mul_assoc x x x⁻¹,mul_inv_cancel,mul_one,mul_inv_cancel]

def literalCProductFailureFrame : OriginalMaskFrame ActualD8CentralProduct where
  a := cpA
  b := cpB
  x
    | .Dprime => cpA
    | .Zprime => cpC
    | _ => 1
  y
    | .Dprime => cpB
    | .W => cpD
    | _ => 1

theorem literalCProductFailureFrame_guards : literalCProductFailureFrame.Guards := by
  intro X
  cases X <;> simp [literalCProductFailureFrame,OriginalMaskFrame.e,comm_one_left,
    comm_one_right,comm_self,cross_CA,cross_CB,cross_DB,cross_AD]

theorem literalCProductFailureFrame_antecedent : literalCProductFailureFrame.Antecedent := by
  refine ⟨literalCProductFailureFrame_guards,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [literalCProductFailureFrame,OriginalMaskFrame.e,OriginalMaskFrame.m,comm_one_left]
  · simp [literalCProductFailureFrame,OriginalMaskFrame.e,OriginalMaskFrame.m,comm_one_left,cross_CB]
  · simp [literalCProductFailureFrame,OriginalMaskFrame.m,comm_one_left]
  · simp [literalCProductFailureFrame,OriginalMaskFrame.m,comm_one_left]
  · simp [literalCProductFailureFrame,OriginalMaskFrame.m,comm_one_left]
  · simp [literalCProductFailureFrame,OriginalMaskFrame.e,OriginalMaskFrame.m,comm_one_left]
  · change commutator cpC cpD=commutator cpA cpB
    rw [second_factor_commutator,first_factor_commutator,centralProduct_agrees_on_central_involutions]

theorem actualD8_central_product_violates_original_eleven_mask_Horn :
    ∃ F : OriginalMaskFrame ActualD8CentralProduct,F.Antecedent ∧ ¬ F.Conclusion := by
  refine ⟨literalCProductFailureFrame,literalCProductFailureFrame_antecedent,?_⟩
  intro h
  change commutator 1 cpB=commutator cpA cpB at h
  rw [comm_one_left,first_factor_commutator] at h
  exact centralProduct_central_involution_ne_one h.symm

end InvariantsUniversality.OneHornD8

#print axioms InvariantsUniversality.OneHornD8.actualD8_central_product_order
#print axioms InvariantsUniversality.OneHornD8.actualD8_central_product_violates_original_eleven_mask_Horn
