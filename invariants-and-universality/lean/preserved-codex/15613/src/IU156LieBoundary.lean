module
public import IU156CubeLieTests
public import IU156LieEngelTransfer
public import IU156Fields

/-! Theorem 15.6.1, Lie algebra row. The proof combines the ordinary
derivation witnesses with the alternating characteristic-three cube. -/
@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
noncomputable section

variable {K G : Type u} [Field K] [LieRing G] [LieAlgebra K G]
variable {c d : Cardinal.{u}} {E : Set (AdditiveWord K × AdditiveWord K)}

def LieCover (c : Cardinal.{u}) (E : Set (AdditiveWord K × AdditiveWord K))
    {I : Type u} (Y : I → Type u) [∀ i, LieRing (Y i)] : Prop :=
  ∀ (A : Type u) [LieRing A] [LieAlgebra K A], Cardinal.mk A ≤ c → LieModels E A →
    ∃ i, ∃ m : A →+ Y i, Function.Injective m ∧ ∀ x y, m ⁅x,y⁆ = ⁅m x,m y⁆

/-- In the exceptional case the field characteristic and all identities of
the cube follow from the given nonzero triple and the repeated-entry law. -/
theorem lie_exceptional_lower (hc : c.IsRegular) (huc : ℵ₀ < c)
    (hd : ℵ₀ ≤ d) (hdc : d < c) (hlarge : c < 2 ^ d) (L : IntervalLadderSystem c d)
    (hK : Cardinal.mk K ≤ c) (hG : LieModels E G) (h : LieEngel.Engel G)
    (a b t : G) (hne : ⁅⁅a,b⁆,t⁆ ≠ 0)
    {I : Type u} (Y : I → Type u) [∀ i, LieRing (Y i)]
    (hHost : ∀ i, Cardinal.mk (Y i) ≤ c) (hCover : LieCover c E Y) :
    2 ^ d ≤ Cardinal.mk I := by
  have : CharP K 3 := LieEngel.char_three K h a b t hne
  apply lower_from_patterns hc huc hd hdc hlarge L (fun i => Fin 13 → Y i)
    (fun _ => Cube.phi) (fun _ => Cube.psi)
    (fun i => interval_finite_tuple_card hc.1 (hHost i) 13) (fun i => Cube.exclusion (Y i))
  intro f
  have hE : LieModels E (Cube.Body K f) :=
    LieEngel.transfer h a b t hne hG (Cube.engel f)
  obtain ⟨i,m,hm,hl⟩ := hCover (Cube.Body K f) (Cube.body_card hc.1 hK f) hE
  exact ⟨i,_,intervalRealizes_map (fun x => m ∘ x)
    (fun b x y => (Cube.phi_map m hm hl b x y).mpr)
    (fun x y z => (Cube.psi_map m hm hl x y z).mpr) (Cube.realize f K)⟩

def LieSharp (c d : Cardinal.{u}) (E : Set (AdditiveWord K × AdditiveWord K)) : Prop :=
  (∀ (I : Type u) (Y : I → Type u) [∀ i, LieRing (Y i)],
    (∀ i, Cardinal.mk (Y i) ≤ c) → LieCover c E Y → 2 ^ d ≤ Cardinal.mk I) ∧
  ((2 : Cardinal.{u}) ^ c = 2 ^ d →
    ∃ (I : Type u) (Y : I → Type u) (inst : ∀ i, LieRing (Y i)), letI := inst
    Cardinal.mk I = 2 ^ d ∧ (∀ i, Cardinal.mk (Y i) ≤ c) ∧ LieCover c E Y)

/-- The ambient hosts are arbitrary Lie rings. The embedding preserves
addition and bracket and has no scalar-linearity requirement. -/
theorem lie_negative_sharp (hc : c.IsRegular) (huc : ℵ₀ < c) (hb : HypothesisB c d)
    (hK : Cardinal.mk K ≤ c) (hG : LieModels E G)
    (a b t : G) (hne : ⁅⁅a,b⁆,t⁆ ≠ 0) : LieSharp c d E := by
  obtain ⟨hd,hdc,hlarge,⟨L⟩⟩ := hb
  have lo (I : Type u) (Y : I → Type u) [∀ i, LieRing (Y i)]
      (hHost : ∀ i, Cardinal.mk (Y i) ≤ c) (hCover : LieCover c E Y) :
      2 ^ d ≤ Cardinal.mk I := by
    by_cases h : LieEngel.Engel G
    · exact lie_exceptional_lower hc huc hd hdc hlarge L hK hG h a b t hne Y hHost hCover
    · unfold LieEngel.Engel at h
      push Not at h
      obtain ⟨q,w,hw⟩ := h
      exact Derivation.lower hc huc hd hdc hlarge L hK hG q w hw Y hHost hCover
  refine ⟨lo,fun h => ?_⟩
  obtain ⟨I,Y,inst,hI,hY,hall⟩ := lie_ring_count hc.1
  have hcov : LieCover c E Y := fun S _ _ hs _ => hall S hs
  exact ⟨I,Y,inst,le_antisymm (hI.trans_eq h) (lo I Y hY hcov),hY,hcov⟩

/-- Theorem 15.6.1, all claims in the Lie algebra row, over the given
field of cardinality at most Λ. -/
theorem lie_boundary (E : Set (AdditiveWord K × AdditiveWord K))
    (hc : c.IsRegular) (huc : ℵ₀ < c) (hK : Cardinal.mk K ≤ c) :
    (LieLaw E → HypothesisA c →
      ∃ (B : Type u) (_ : LieRing B) (_ : LieAlgebra K B),
        Cardinal.mk B ≤ c ∧ LieModels E B ∧
          ∀ (A : Type u) [LieRing A] [LieAlgebra K A],
            Cardinal.mk A ≤ c → LieModels E A →
            ∃ e : A →ₗ[K] B, Function.Injective e ∧ ∀ x y, e ⁅x,y⁆ = ⁅e x,e y⁆) ∧
    (¬ LieLaw E → ∀ d, HypothesisB c d → LieSharp c d E) := by
  refine ⟨lie_positive E hc.1 hK,?_⟩
  intro h d hb
  unfold LieLaw at h
  push Not at h
  obtain ⟨A,inst,alg,hA,a,b,t,hne⟩ := h
  exact lie_negative_sharp hc huc hb hK hA a b t hne

#print axioms lie_exceptional_lower
#print axioms lie_negative_sharp
#print axioms lie_boundary
end
end IU.Root.Ch17.JointGroups.Boundary
