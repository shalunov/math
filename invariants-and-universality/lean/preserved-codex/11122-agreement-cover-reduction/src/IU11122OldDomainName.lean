import IU11122GroundAgreementSet

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

open IU16410.CohenRealization.BinaryNames (childBound)

def OldPairFormula : Formula :=
  Syntax.ex (Syntax.ex (Syntax.both (.mem 1 3) (Syntax.ordered 1 0 2)))

theorem old_pair_holds (V : ZFCModel.{0}) (env : Nat → V.obj) (t : V.obj) :
    OldPairFormula.holds V.mem (push t env) ↔
      ∃ i y, V.mem i (env 0) ∧ t = V.ordered i y := by
  unfold OldPairFormula
  rw [Syntax.holds_ex V.toSets]
  apply exists_congr
  intro i
  rw [Syntax.holds_ex V.toSets]
  apply exists_congr
  intro y
  rw [Syntax.holds_both V.toSets,Syntax.holds_ordered V.toSets _ V.laws]
  rfl

theorem subgraph_app (mf : V.Map f Y S) (sub : V.sub X Y)
    (rule : ∀ t, V.mem t g ↔ V.mem t f ∧ ∃ i y, V.mem i X ∧ t = V.ordered i y) :
    V.Map g X S ∧ ∀ i, V.mem i X → V.app g i = V.app f i := by
  obtain ⟨e,me,eq⟩ := restrict_map mf sub
  have same : g = e := by
    apply V.laws.ext
    intro t
    rw [rule]
    constructor
    · rintro ⟨h,i,y,mi,rfl⟩
      have ey := map_at mf (show V.atPair f i y from h)
      rw [← ey,← eq i mi]
      exact (me.2 _ mi).2
    intro hit
    obtain ⟨i,mi,rfl⟩ := me.1 _ hit
    rw [eq _ mi]
    exact ⟨(mf.2 _ (sub _ mi)).2,_,_,mi,rfl⟩
  exact same.symm ▸ (show V.Map e X S ∧ ∀ i, V.mem i X → V.app e i = V.app f i from ⟨me,eq⟩)

variable {ord : Forcing.Order V.toSets} (P : Presentation ord)

/-- A name total on the entire extension line below the given condition. -/
def FullGraphBelow (p τ : V.obj) :=
  ∀ {G : Set V.obj} (gen : Generic ord G), p ∈ G →
    ∃ S, (extension P gen).Map (gen.name τ) S S ∧
      ∀ z, (extension P gen).mem z S ↔ SignedCut (extension P gen) z

/-- A single bounded separation name works simultaneously in all
generics containing p. Only its domain is restricted. -/
theorem old_domain_name (hs : ∀ i, V.mem i S ↔ SignedCut V i) (tot : FullGraphBelow P p τ) :
    ∃ σ, GraphBelow P p S σ ∧ ∀ {G : Set V.obj} (gen : Generic ord G), p ∈ G →
      ∀ i, V.mem i S → (extension P gen).app (gen.name σ) (check P gen i) =
        (extension P gen).app (gen.name τ) (check P gen i) := by
  obtain ⟨s,lab⟩ := labels_total V P.carrier S
  obtain ⟨T,prod⟩ := V.cartesian (childBound V τ) P.carrier
  obtain ⟨σ,_,code⟩ := subset_code P τ T prod OldPairFormula (V.env s)
  have all {G : Set V.obj} (gen : Generic ord G) (gp : p ∈ G) :
      ∃ Y, (extension P gen).Map (gen.name σ) (check P gen S) Y ∧
        (∀ y, (extension P gen).mem y Y ↔ SignedCut (extension P gen) y) ∧
        ∀ i, V.mem i S → (extension P gen).app (gen.name σ) (check P gen i) =
          (extension P gen).app (gen.name τ) (check P gen i) := by
    let M := extension P gen
    obtain ⟨Y,map,hy⟩ := tot gen gp
    have sub : M.sub (check P gen S) Y := by
      intro x mx
      obtain ⟨i,mi,rfl⟩ := (old_members P gen S x).mp mx
      exact (hy _).mpr (signedCut_check P gen ((hs _).mp mi))
    obtain ⟨m,e⟩ := subgraph_app (g := gen.name σ) map sub (by
      intro t
      apply (fixed_sub_value gen (show FixedSub ord τ σ OldPairFormula (V.env s) from code) t).trans
      have h := old_pair_holds M (gen.name ∘ V.env s) t
      change _ ↔ ∃ i y, M.mem i (gen.name s) ∧ t = M.ordered i y at h
      rw [← check_eq P gen lab] at h
      exact and_congr Iff.rfl h)
    exact ⟨Y,m,hy,fun i mi => e _ ((old_iff P gen _ _).mpr mi)⟩
  refine ⟨σ,?_,?_⟩
  · intro G gen gp
    obtain ⟨Y,m,hy,_⟩ := all gen gp
    exact ⟨Y,m,hy⟩
  intro G gen gp
  obtain ⟨_,_,_,e⟩ := all gen gp
  exact e

end
end IU11122
