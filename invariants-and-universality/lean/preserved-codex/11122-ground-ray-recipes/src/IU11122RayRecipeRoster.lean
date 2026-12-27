import IU11122RayIntervalGuard

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b S c g Q K H R A B L U e f t n m x y q p i l r : V.obj}

/-- The positionwise guard as an internal graph predicate. The roster
and candidate recipe will be bounded separately by their map spaces. -/
def RecipeAt (V : ZFCModel.{0}) (X g e q p : V.obj) :=
  ∀ n, V.mem n V.omega → ∃ i a, V.atPair e n i ∧ V.atPair p n a ∧ RayChoice V X g q i a

theorem dRecipeAt (V : ZFCModel.{0}) (X g e q p : Nat) :
    V.D (fun z => RecipeAt V (z X) (z g) (z e) (z q) (z p)) := by
  unfold RecipeAt
  repeat' first | apply dRayChoice | apply D.atPair | apply D.every | apply D.imp |
    apply D.some | apply D.both | apply liftatom | apply tOmega | apply tIndex

theorem single_ray_recipe (cat : OpenCatalog V K) (me : V.Map e V.omega K) (X g q : V.obj) :
    ∃ p, V.Map p V.omega K ∧ RecipeAt V X g e q p := by
  obtain ⟨r,rel⟩ := V.relate V.omega K (push X (push g (push e (V.env q))))
    (fun z => ∃ i, V.atPair (z 4) (z 0) i ∧ RayChoice V (z 2) (z 3) (z 5) i (z 1))
    (by repeat' first | apply D.some | apply D.both | apply D.atPair | apply dRayChoice)
  change V.Rel V.omega K r (fun n a => ∃ i, V.atPair e n i ∧ RayChoice V X g q i a) at rel
  obtain ⟨p,mp,read⟩ := select rel (by
    intro n mn
    obtain ⟨mi,edge⟩ := me.2 n mn
    by_cases yes : RaySafe V X g q (V.app e n)
    · exact ⟨_,mi,_,edge,.inl ⟨yes,rfl⟩⟩
    exact ⟨_,pad_mem cat,_,edge,.inr ⟨yes,rfl⟩⟩)
  refine ⟨p,mp,?_⟩
  intro n mn
  obtain ⟨i,hi,h⟩ := read _ mn
  exact ⟨i,_,hi,(mp.2 _ mn).2,h⟩

theorem ray_recipe_roster (cat : OpenCatalog V K) (me : V.Map e V.omega K)
    (space : RecipeSpace V K R) (X g Q : V.obj) :
    ∃ A, V.Map A Q R ∧ ∀ q, V.mem q Q → RecipeAt V X g e q (V.app A q) := by
  obtain ⟨r,rel⟩ := V.relate Q R (push X (push g (V.env e)))
    (fun z => RecipeAt V (z 2) (z 3) (z 4) (z 0) (z 1)) (dRecipeAt V 5 6 7 0 1)
  change V.Rel Q R r (RecipeAt V X g e) at rel
  exact select rel (by
    intro q _
    obtain ⟨p,mp,sel⟩ := single_ray_recipe cat me X g q
    exact ⟨p,(space p).mpr mp,sel⟩)

theorem recipe_at_choice (me : V.Map e V.omega K) (mp : V.Map p V.omega K)
    (sel : RecipeAt V X g e q p) (mn : V.mem n V.omega) :
    RayChoice V X g q (V.app e n) (V.app p n) := by
  obtain ⟨i,a,ei,pa,h⟩ := sel n mn
  rw [map_at me ei,map_at mp pa]
  exact h

/-- Soundness uses the test on the entire interval. Completeness only
needs the local existence of a passing neighborhood at the tested point. -/
theorem ray_recipe_exact (mg : V.Map g X S) (basis : LocalRayBasis V X Q g)
    (mq : V.mem q Q) (cat : OpenCatalog V K) (me : V.Map e V.omega K)
    (onto : V.Onto e V.omega K) (sel : RecipeAt V X g e q p)
    (run : OpenRecipeRun V X b K H p L U) (x : V.obj) :
    V.mem x U ↔ V.mem x X ∧ V.mem q (V.app g x) := by
  have choice (n) (mn : V.mem n V.omega) := recipe_at_choice me run.events.1 sel mn
  rw [run.literal]
  constructor
  · rintro ⟨mx,n,l,r,mn,tag,test⟩
    obtain ⟨_,_,all⟩ := (ray_choice_pair (choice n mn) mg).mp tag
    exact ⟨mx,all _ mx test⟩
  rintro ⟨mx,hit⟩
  obtain ⟨l,r,_,_,lt,test,all⟩ := basis q mq x mx hit
  obtain ⟨n,mn,ei⟩ := onto _ (pair_mem_open cat lt)
  exact ⟨mx,n,l,r,mn,(ray_choice_pair (choice n mn) mg).mpr ⟨ei,lt,all⟩,test⟩

end
end IU11122
