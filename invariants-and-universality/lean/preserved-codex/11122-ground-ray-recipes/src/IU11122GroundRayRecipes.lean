import IU11122RayRecipeRoster

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b S c g Q K H R A B L U e f t n m x y q p i l r : V.obj}

/-- One catalog, enumeration and evaluation graph, shared by the entire
signed rational pool. Both the recipes and their events are internal maps. -/
structure GroundRayRecipes (V : ZFCModel.{0}) (X b S c Q g K H e R A t B : V.obj) : Prop where
  book : OpenBook V X b K H
  enumeration : V.Map e V.omega K
  onto : V.Onto e V.omega K
  evaluator : RecipeEvaluator V X b K H R t
  family : V.Map A Q R
  guarded : ∀ q, V.mem q Q → RecipeAt V X g e q (V.app A q)
  choice : ∀ q, V.mem q Q → ∀ n, V.mem n V.omega →
    RayChoice V X g q (V.app e n) (V.app (V.app A q) n)
  intervals : ∀ q, V.mem q Q → ∀ n, V.mem n V.omega → ∀ l r,
    V.app (V.app A q) n = openPair V l r ↔ V.app e n = openPair V l r ∧ LessQ V l r ∧
      ∀ y, V.mem y X → OpenTest V l r y → V.mem q (V.app g y)
  repeated : ∀ q, V.mem q Q → ∀ n m, V.mem n V.omega → V.mem m V.omega →
    V.app e n = V.app e m → V.app (V.app A q) n = V.app (V.app A q) m
  padding : ∀ q, V.mem q Q → ∀ n, V.mem n V.omega →
    V.app e n = openPad V → V.app (V.app A q) n = openPad V
  events : V.Map B Q b
  evaluated : ∀ q, V.mem q Q → V.app B q = V.app t (V.app A q)
  run : ∀ q, V.mem q Q → ∃ L, OpenRecipeRun V X b K H (V.app A q) L (V.app B q)
  exactRay : ∀ q, V.mem q Q → ∀ x, V.mem x (V.app B q) ↔ V.mem x X ∧ V.mem q (V.app g x)
  signedRay : ∀ q, SignedQ V q → ∀ x, V.mem x (V.app B q) ↔ SignedCut V x ∧ V.mem q (V.app g x)
  emptyRay : ∀ q, V.mem q Q → (∀ x, V.mem x X → ¬ V.mem q (V.app g x)) → V.app B q = V.empty
  measurable : Meas V.toSets X b S c g

/-- Construct all ray recipes simultaneously from a ground graph and
relative basis openness. No family of local witnesses is an input. -/
theorem ground_ray_recipes (hx : ∀ x, V.mem x X ↔ SignedCut V x) (rb : Rays V X b)
    (hs : ∀ y, V.mem y S ↔ SignedCut V y) (rc : Rays V S c)
    (sq : ∀ q, V.mem q Q ↔ SignedQ V q) (mg : V.Map g X S)
    (basis : LocalRayBasis V X Q g) :
    ∃ K H e R A t B, GroundRayRecipes V X b S c Q g K H e R A t B := by
  obtain ⟨K,H,book⟩ := open_book rb
  obtain ⟨e,me,onto⟩ := open_catalog_enumeration sq book.1
  obtain ⟨R,space⟩ := recipe_space V K
  obtain ⟨t,ev⟩ := recipe_evaluator rb book space
  obtain ⟨A,ma,raw⟩ := ray_recipe_roster book.1 me space X g Q
  obtain ⟨B,mb,read⟩ := compose_internal ma ev.graph
  have sel (q) (mq : V.mem q Q) (n) (mn : V.mem n V.omega) :=
    recipe_at_choice me ((space _).mp (ma.2 _ mq).1) (raw q mq) mn
  have runs (q) (mq : V.mem q Q) : ∃ L, OpenRecipeRun V X b K H (V.app A q) L (V.app B q) := by
    rw [read q mq]
    exact ev.run _ (ma.2 _ mq).1
  have exactRead (q) (mq : V.mem q Q) (x) :
      V.mem x (V.app B q) ↔ V.mem x X ∧ V.mem q (V.app g x) := by
    obtain ⟨_,run⟩ := runs q mq
    exact ray_recipe_exact mg basis mq book.1 me onto (raw q mq) run x
  refine ⟨K,H,e,R,A,t,B,book,me,onto,ev,ma,raw,sel,?_,?_,?_,mb,read,runs,exactRead,?_,?_,?_⟩
  · exact fun q mq n mn _ _ => ray_choice_pair (sel q mq n mn) mg
  · intro q mq n m mn mm eq
    have a := sel q mq n mn
    rw [eq] at a
    exact ray_choice_unique a (sel q mq m mm)
  · intro q mq n mn eq
    have a := sel q mq n mn
    rw [eq] at a
    exact ray_choice_pad a
  · intro q hq x
    rw [exactRead q ((sq q).mpr hq) x,hx x]
  · intro q mq none
    refine empty_bound (V := V) ?_
    intro x hit
    obtain ⟨mx,yes⟩ := (exactRead q mq x).mp hit
    exact (none x mx yes).elim
  refine meas_signed rb.1 rc hs mg ?_
  intro q hq
  have mq := (sq q).mpr hq
  exact ⟨_,(mb.2 q mq).1,fun x mx => (exactRead q mq x).trans (and_iff_right mx)⟩

end
end IU11122
