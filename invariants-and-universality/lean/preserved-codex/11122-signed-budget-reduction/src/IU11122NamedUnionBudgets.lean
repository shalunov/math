import IU11122SignedChargedRecipes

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

/-- The level and prefix indices run through the entire internal omega.
The event in a prefix is formed by decoding the flattened name's entries
in the interpreting model. No bounds are asserted for other generics. -/
def ArrayBudget (V : ZFCModel.{0}) (S c η H W : V.obj) :=
  ∀ m : N V, 0 < m → ∀ i, V.mem i V.omega →
    ∃ u, V.mem u c ∧ V.sub u S ∧ Small V η u m.val ∧
      ∀ z, V.mem z u ↔ ∃ j, V.mem j i ∧ V.mem z (V.app H (V.app W (V.ordered m.val j)))

theorem named_prefix_budget {D₀ : V.obj}
    (pr : Probability V.toSets S c η) (chg : ChargedRecipes V S c η J H R D₀ Z)
    (rows : ∀ n m, V.mem n V.omega → V.mem m V.omega →
      V.app W (V.ordered n m) = V.app (V.app D₀ n) m) :
    ArrayBudget V S c η H W := by
  intro m hm i mi
  obtain ⟨f,u,g,run,pref,bd⟩ := chg.2 _ hm
  obtain ⟨v,pv,read⟩ := measurable_prefixes pr.1 run.events.2.1
  have sm := (union_ceiling_iff pr run.events.2.1 run.union pv).mp
    ((union_ceiling_iff pr run.events.2.1 run.union pref).mpr bd)
  refine ⟨_,(pv.1.2 _ mi).1,(V.laws.power_spec _ _).mp (pr.1.1 _ (pv.1.2 _ mi).1),sm _ mi,fun z => (read i mi z).trans ?_⟩
  apply exists_congr
  intro j
  apply and_congr_right
  intro ji
  have mj := V.omega_ord.1 _ mi _ ji
  rw [rows _ _ m.num mj,run.events.2.2 _ mj]

theorem charged_iff_null (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η)
    (book : OpenBook V S c J H) (space : RecipeSpace V J R)
    (sub : V.sub Z S) :
    (∃ D₀, ChargedRecipes V S c η J H R D₀ Z) ↔ ¬ NoNullHull V c η Z := by
  refine ⟨?_,null_charged_recipes hs rc law book space sub⟩
  rintro ⟨D₀,chg⟩ pos
  obtain ⟨_,u,_,_,mu,no,zu,_⟩ := charged_recipes_hull rc law.1 book sub chg
  exact pos ⟨u,mu,no,zu⟩

end
end IU11122
