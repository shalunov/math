import IU11122SignedOpenRealization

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

/-- One map into the genuine recipe space, with the predicate on the
charges of *actual finite unions*. Row zero is not used for a budget. -/
def ChargedRecipes (V : ZFCModel.{0}) (S c η J H R D₀ Z : V.obj) :=
  RecipeCovers V J H R D₀ Z ∧ ∀ m : N V, 0 < m →
    ∃ f u g, OpenRecipeRun V S c J H (V.app D₀ m.val) f u ∧
      Prefixes V c f g ∧ ∀ i, V.mem i V.omega → Small V η (V.app g i) m.val

theorem null_charged_recipes (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η)
    (book : OpenBook V S c J H) (space : RecipeSpace V J R)
    (sub : V.sub Z S) (nn : ¬ NoNullHull V c η Z) :
    ∃ D₀, ChargedRecipes V S c η J H R D₀ Z := by
  obtain ⟨t,ev⟩ := recipe_evaluator rc book space
  have small := (signed_length_open_sandwich hs rc law sub).2.mp nn
  obtain ⟨r,rel⟩ := V.relate V.omega R (push t (push Z (push η (V.env V.empty))))
    (fun z => ∃ u, V.atPair (z 2) (z 1) u ∧ V.sub (z 3) u ∧
      (z 0 = z 5 ∨ GuardedSmall V (z 4) u (z 0)))
    (by repeat' first | apply dGuardedSmall | apply D.atPair | apply D.sub | apply D.some | apply D.both | apply D.either | apply D.equal)
  change V.Rel V.omega R r (fun n p => ∃ u, V.atPair t p u ∧ V.sub Z u ∧
    (n = V.empty ∨ GuardedSmall V η u n)) at rel
  obtain ⟨D₀,md,sel⟩ := select rel (by
    intro n mn
    have existsU : ∃ u, V.mem u c ∧ OpenOnLine V S u ∧ V.sub Z u ∧
        (n = V.empty ∨ GuardedSmall V η u n) := by
      by_cases eq : n = V.empty
      · exact ⟨_,rc.1.2.1,open_line_space hs,sub,.inl eq⟩
      obtain ⟨u,mu,ou,zu,sm⟩ := small ⟨n,mn⟩ (N.pos.mpr eq)
      exact ⟨u,mu,ou,zu,.inr ((guarded_small_iff law.1 mu).mpr sm)⟩
    obtain ⟨u,mu,ou,zu,budget⟩ := existsU
    obtain ⟨p,f,run⟩ := open_realization rc book ((V.laws.power_spec _ _).mp (rc.1.1 _ mu)) ou
    have mp := (space _).mpr run.events.1
    obtain ⟨w,rw⟩ := ev.run _ mp
    have eq := (recipe_result_unique rw.events rw.union run.events run.union).2
    have edge := (ev.graph.2 _ mp).2
    rw [eq] at edge
    exact ⟨p,mp,u,edge,zu,budget⟩)
  refine ⟨D₀,⟨space,md,?_⟩,?_⟩
  · intro n mn z mz
    obtain ⟨u,edge,zu,_⟩ := sel _ mn
    obtain ⟨f,run⟩ := ev.run _ (md.2 _ mn).1
    have mem : V.mem z (V.app t (V.app D₀ n)) := by rw [map_at ev.graph edge]; exact zu _ mz
    obtain ⟨i,mi,m⟩ := (run.union z).mp mem
    rw [run.events.2.2 _ mi] at m
    exact ⟨i,mi,m⟩
  intro m hm
  obtain ⟨u,edge,_,bd⟩ := sel _ m.num
  obtain ⟨f,run⟩ := ev.run _ (md.2 _ m.num).1
  obtain ⟨g,pref,_⟩ := measurable_prefixes rc.1 run.events.2.1
  refine ⟨_,_,_,run,pref,(union_ceiling_iff law.1 run.events.2.1 run.union pref).mp ?_⟩
  apply (guarded_small_iff law.1 run.measured).mp
  rw [map_at ev.graph edge]
  exact bd.resolve_left (N.pos.mp hm)

theorem charged_recipes_hull {D₀ : V.obj}
    (rc : Rays V S c) (pr : Probability V.toSets S c η)
    (book : OpenBook V S c J H) (sub : V.sub Z S)
    (chg : ChargedRecipes V S c η J H R D₀ Z) :
    ∃ f u, V.Map f V.omega c ∧
      (∀ n, V.mem n V.omega → ∃ a, OpenRecipeRun V S c J H (V.app D₀ n) a (V.app f n)) ∧
      V.mem u c ∧ V.app η u = V.empty ∧ V.sub Z u ∧
      ∀ z, V.mem z u ↔ V.mem z S ∧ ∀ i, V.mem i V.omega → V.mem z (V.app f i) := by
  obtain ⟨cov,bd⟩ := chg
  obtain ⟨t,ev⟩ := recipe_evaluator rc book cov.1
  obtain ⟨f,mf,cf⟩ := compose_internal cov.2.1 ev.graph
  have all (n) (mn : V.mem n V.omega) :
      ∃ a, OpenRecipeRun V S c J H (V.app D₀ n) a (V.app f n) := by
    rw [cf n mn]
    exact ev.run _ (cov.2.1.2 _ mn).1
  obtain ⟨u,mu,rd⟩ := cover_intersection pr.1 mf
  refine ⟨f,u,mf,all,mu,?_,?_,rd⟩
  · by_contra ne
    obtain ⟨m,hm,hit⟩ := (nonempty_reciprocal_iff (pr.2.2.1 _ mu)).mp ne
    obtain ⟨a,w,g,run,pref,sm⟩ := bd m hm
    obtain ⟨e,cur⟩ := all _ m.num
    have no := (union_ceiling_iff pr run.events.2.1 run.union pref).mpr sm
    rw [(recipe_result_unique run.events run.union cur.events cur.union).2] at no
    exact no (measure_mono pr mu (mf.2 _ m.num).1
      (fun z mz => ((rd _).mp mz).2 _ m.num) _ hit)
  intro z mz
  refine (rd _).mpr ⟨sub _ mz,fun i mi => ?_⟩
  obtain ⟨a,run⟩ := all i mi
  obtain ⟨n,mn,hit⟩ := cov.2.2 i mi z mz
  exact (run.union _).mpr ⟨n,mn,by rw [run.events.2.2 _ mn]; exact hit⟩

end
end IU11122
