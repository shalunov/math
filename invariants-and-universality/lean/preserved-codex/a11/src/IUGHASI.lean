import IUGHForestDim
import IUGHDimASI

/-! Three Borel colors from two finite-component layers at radius four.
Each one-neighborhood is Borel bipartite by local transfer. Taking the
first available independent side leaves an independent remainder. -/
namespace IUA11
open GH Set
open scoped Classical

variable {X : Type} {G : SimpleGraph X}

private theorem proper_pattern (acyc : G.IsAcyclic) :
    ∃ c : X → Bool, ∀ i, Bound G 1 {x | c x = i} 0 := by
  let c (x : X) := decide ((acyc.coloringTwo x).val = 0)
  have proper {x y} (e : G.Adj x y) (h : c x = c y) : False := by
    apply acyc.coloringTwo.valid e
    apply Fin.ext
    simp only [c,decide_eq_decide] at h
    omega
  refine ⟨c,?_⟩
  intro i x y f
  induction f with
  | start => exact near_self _ _ _
  | @step z y p e hy ih =>
    rcases near_succ.mp e with rfl|⟨w,hw,h⟩
    · exact ih
    have he : w = y := by simpa [Near] using h
    subst w
    exact (proper hw ((show c z = i from p.right).trans (Eq.symm hy))).elim

private theorem finite_thick [G.LocallyFinite] (S : Set X)
    (fin : ∀ v, {w | F G 4 S v w}.Finite) (x : X) :
    {y | F G 1 (thick G 1 S) x y}.Finite := by
  by_cases hx : x ∈ thick G 1 S
  · obtain ⟨v,hv,d⟩ := hx
    apply ((fin v).biUnion (fun w _ => ball_fin G 1 w)).subset
    intro y f
    obtain ⟨w,hw,e⟩ := f.right
    exact mem_biUnion ((f.project (Subset.refl _) hv d hw e).mono (Subset.refl _) (by decide))
      (near_symm e)
  exact finite_empty.subset fun _ f => (hx f.left).elim

variable [MeasurableSpace X] [StandardBorelSpace X] [G.LocallyFinite]

theorem forest_three_color (adj : MeasurableSet {p : X × X | G.Adj p.1 p.2})
    (acyc : G.IsAcyclic) (S : Bool → Set X) (ms : ∀ i, MeasurableSet (S i))
    (cov : ∀ x, x ∈ S false ∨ x ∈ S true)
    (fin : ∀ i v, {w | F G 4 (S i) v w}.Finite) :
    ∃ c : X → Fin 3, Measurable c ∧ ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y := by
  obtain ⟨c,hc⟩ := proper_pattern acyc
  choose g mg bg using fun i => Local.transfer adj (measThick adj 1 (ms i))
    (finite_thick (S i) (fin i)) c hc
  let U (i : Bool) := {x ∈ thick G 1 (S i) | g i x = false}
  have mu (i) : MeasurableSet (U i) :=
    (measThick adj 1 (ms i)).inter (measurableSet_eq_fun (mg i) measurable_const)
  let k (x : X) : Fin 3 := if x ∈ U false then 0 else if x ∈ U true then 1 else 2
  refine ⟨k,Measurable.ite (mu false) measurable_const
    (Measurable.ite (mu true) measurable_const measurable_const),?_⟩
  intro x y e h
  have near : Near G 1 x y :=
    near_succ.mpr (.inr ⟨y,e,near_self _ _ _⟩)
  have sep (i : Bool) (hx : x ∈ thick G 1 (S i)) (hy : y ∈ thick G 1 (S i))
      (he : g i x = g i y) : False := by
    have hz := bg i (g i y) (F.step (.start ⟨hx,he⟩) near ⟨hy,rfl⟩)
    exact e.ne (by simpa [Near] using hz)
  have dis (i : Bool) (hx : x ∈ U i) (hy : y ∈ U i) : False :=
    sep i hx.1 hy.1 (hx.2.trans hy.2.symm)
  have cover (i : Bool) (hx : x ∉ U i) (hy : y ∉ U i) (h : x ∈ S i) : False := by
    have ax : x ∈ thick G 1 (S i) := ⟨x,h,near_self _ _ _⟩
    have ay : y ∈ thick G 1 (S i) := ⟨x,h,near_symm near⟩
    apply sep i ax ay
    have fx : g i x ≠ false := fun h => hx ⟨ax,h⟩
    have fy : g i y ≠ false := fun h => hy ⟨ay,h⟩
    exact (Bool.eq_true_of_not_eq_false fx).trans (Bool.eq_true_of_not_eq_false fy).symm
  unfold k at h
  split_ifs at h <;> first | contradiction | exact dis false (by assumption) (by assumption) |
    exact dis true (by assumption) (by assumption) | exact (cov x).elim (cover false (by assumption) (by assumption)) (cover true (by assumption) (by assumption))

end IUA11
