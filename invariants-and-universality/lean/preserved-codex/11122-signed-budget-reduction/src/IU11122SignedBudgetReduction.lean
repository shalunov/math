import IU11122NamedUnionBudgets

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G₀ : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G₀)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

/-- A positive conditional parameter locus in V, together with the
simultaneous finite union bounds in the given extension on the very
array from the same bank. No bound on the ground real sections is
built into this predicate. -/
def NamedBudgetObstruction (S c η Z p : V.obj) (S' c' η' : (𝓔).obj) :=
  ∃ J' H' R' D', OpenBook 𝓔 S' c' J' H' ∧
    ChargedRecipes 𝓔 S' c' η' J' H' R' D' (ι Z) ∧
    ∃ K₀ H J T q τ f X U t s y δ r ν g W a B₀ Y β D₀ e L₀ R,
      OpenBook V S c K₀ H ∧ RecipeQueries V K₀ J T q ∧ Bank fair P p τ q f ∧
      (𝓔).Map (gen.name τ) (ι J) J' ∧
      (∀ n m, (𝓔).mem n (𝓔).omega → (𝓔).mem m (𝓔).omega →
        (𝓔).app (gen.name τ) ((𝓔).ordered n m) = (𝓔).app ((𝓔).app D' n) m) ∧
      ArrayBudget 𝓔 S' c' η' H' (gen.name τ) ∧
      SectionTable V S b q H f X U ∧ t ∈ G₀ ∧ Positive V.toSets b μ t ∧
      Stronger V.toSets μ t p ∧ SectionFactor V j x b μ S q H f X U t s y δ r ν g W a ∧
      Positive V.toSets c η B₀ ∧ V.sub Z B₀ ∧
      (∀ z, V.mem z B₀ ↔ V.mem z S ∧
        ∀ n, V.mem n V.omega → Stronger V.toSets ν a (V.app W (V.ordered n z))) ∧
      JointFullLocus V S c y δ ν a W B₀ Y β D₀ e L₀ R

theorem checked_line_subset {S' : (𝓔).obj}
    (hs : ∀ z, V.mem z S ↔ SignedCut V z) (sub : V.sub Z S)
    (hs' : ∀ z, (𝓔).mem z S' ↔ SignedCut 𝓔 z) :
    (𝓔).sub (ι Z) S' := by
  intro y my
  obtain ⟨z,mz,rfl⟩ := (old_members P gen _ _).mp my
  exact (hs' _).mpr (signedCut_check P gen ((hs _).mp (sub _ mz)))

theorem obstruction_iff_null_hull {S' c' η' : (𝓔).obj}
    (hs : ∀ z, V.mem z S ↔ SignedCut V z) (rc : Rays V S c)
    (sub : V.sub Z S) (pos : NoNullHull V c η Z)
    (hs' : ∀ z, (𝓔).mem z S' ↔ SignedCut 𝓔 z) (rc' : Rays 𝓔 S' c')
    (law' : SignedRayLaw 𝓔 S' c' η') (gp : p ∈ G₀) :
    NamedBudgetObstruction fair P gen S c η Z p S' c' η' ↔ ¬ NoNullHull 𝓔 c' η' (ι Z) := by
  have sub' := checked_line_subset fair P gen hs sub hs'
  constructor
  · rintro ⟨_,_,_,D',book,chg,_⟩
    exact (charged_iff_null hs' rc' law' book chg.1.1 sub').mp ⟨D',chg⟩
  intro nn
  obtain ⟨J',H',fresh⟩ := open_book rc'
  obtain ⟨R',space⟩ := recipe_space 𝓔 J'
  obtain ⟨D',chg⟩ := null_charged_recipes hs' rc' law' fresh space sub' nn
  obtain ⟨K₀,H,J,T,q,τ,f,X,U,t,s,y,δ,r,ν,g,W,a,B₀,Y,β,D₀,e,L₀,R,book,rq,bank,mw,
    rows,more⟩ := positive_cover_reduction fair P gen hs rc sub pos hs' rc'
      p gp J' H' R' D' fresh chg.1
  exact ⟨J',H',R',D',fresh,chg,K₀,H,J,T,q,τ,f,X,U,t,s,y,δ,r,ν,g,W,a,B₀,Y,β,D₀,e,L₀,R,
    book,rq,bank,mw,rows,named_prefix_budget law'.1 chg rows,more⟩

/-- The obstruction and the bounded closed case are on the same
checked old set and the same physical extension. This is a dichotomy. -/
theorem signed_budget_reduction {S' c' η' f' : (𝓔).obj}
    (hs : ∀ z, V.mem z S ↔ SignedCut V z) (rc : Rays V S c)
    (law : SignedRayLaw V S c η) (sub : V.sub Z S) (pos : NoNullHull V c η Z)
    (hs' : ∀ z, (𝓔).mem z S' ↔ SignedCut 𝓔 z) (rc' : Rays 𝓔 S' c')
    (law' : SignedRayLaw 𝓔 S' c' η') (gp : p ∈ G₀)
    (mf : Meas (𝓔).toSets S' c' S' c' f') :
    ¬ LebesgueLengthNull V Z ∧
    (NamedBudgetObstruction fair P gen S c η Z p S' c' η' ∨
      ∃ m : N 𝓔, 0 < m ∧ ∃ h T a, (𝓔).mem h c' ∧ OpenOnLine 𝓔 S' h ∧ Small 𝓔 η' h m.val ∧
        (𝓔).mem T c' ∧ Diff (𝓔).toSets S' h T ∧ LineContinuousOn 𝓔 S' f' T ∧
        (∀ y, (𝓔).mem y T → SignedBox 𝓔 (m+m) y) ∧ Intersection (𝓔).toSets (ι Z) T a ∧
        NoNullHull 𝓔 c' η' a ∧ ¬ LebesgueLengthNull 𝓔 a) := by
  refine ⟨length_positive_of_no_null_hull hs rc law sub pos,?_⟩
  by_cases keep : NoNullHull 𝓔 c' η' (ι Z)
  · exact .inr (signed_bounded_lusin hs' rc' law' mf (checked_line_subset fair P gen hs sub hs') keep)
  exact .inl ((obstruction_iff_null_hull fair P gen hs rc sub pos hs' rc' law' gp).mpr keep)

end
end IU11122
