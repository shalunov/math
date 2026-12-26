import IU221InputSyntax
open IU16410 IU823FO IU821FO IU821FO.Uniform IU222FO IU221FO
noncomputable section
namespace IU221FO.Syntax
universe u
open Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 6500
variable {f g h l w : ∀ M : Model.{u}, E M → M.obj}
variable {i j : ∀ M : Model.{u}, E M → N M}
variable {x y : ∀ M : Model.{u}, E M → Real M}

theorem stageCode (a : R x) (b : B i) (c : B j) (d : R y) :
    U fun M s => stage (x M s) (i M s) (j M s) (y M s) := by
  unfold stage
  repeat' first | with_reducible apply U.cyl | with_reducible apply U.mark | unif1
  all_goals first | exact a.up | exact b.up | exact c.up | exact d.up

theorem usedCode (a : T f) (b : T g) (c : B i) :
    U fun M s => Used M (f M s) (g M s) (i M s) := by
  unfold Used serial; unif
  all_goals first | exact a.up | exact b.up | exact c.up | exact a.up.up | exact b.up.up | exact c.up.up

theorem sameCode (a : T f) (b : T g) (c : R x) (d : R y) (t : B i) :
    U fun M s => Same (f M s) (g M s) (x M s) (y M s) (i M s) := by
  unfold Same
  repeat' first | with_reducible apply usedCode | unif1
  all_goals first | exact a.up | exact b.up | exact c.up | exact d.up | exact t.up

theorem sitesCode (a : T f) (b : T g) (c : R x) :
    U fun M s => SitesOnly (f M s) (g M s) (x M s) := by
  unfold SitesOnly
  repeat' first | with_reducible apply sameCode | with_reducible apply stageCode | unif1
  all_goals first | exact a.up.up.up.up | exact b.up.up.up.up | exact c.up.up.up.up

theorem nearCode (a : T f) (b : T g) (c : T h) (d : T l) (t : B i) :
    U fun M s => Near M (f M s) (g M s) (h M s) (l M s) (i M s) := by
  unfold Near serial IU222FO.row; unif
  all_goals first | exact a.up | exact b.up.up | exact c.up.up | exact d.up.up | exact t.up.up

theorem arrayOpenCode (a : T f) (b : T g) (c : R x) (d : B i) (t : T h) :
    U fun M s => ArrayOpen (f M s) (g M s) (x M s) (i M s) (h M s) := by
  unfold ArrayOpen ArrayStage
  repeat' first | with_reducible apply sampleCode | with_reducible apply stageCode | unif1
  all_goals first | exact a.up.up | exact b.up.up | exact c.up.up | exact d.up.up | exact t.up.up

syntax "ucover1" : tactic
macro_rules
 | `(tactic| ucover1) => `(tactic| first
   | with_reducible apply nearCode
   | with_reducible apply arrayOpenCode
   | with_reducible apply rowsCode
   | unif1)

theorem openCode (a : T f) (b : T g) (c : R x) :
    U fun M s => ProductOpen (f M s) (g M s) (x M s) := by
  unfold ProductOpen; repeat' ucover1
  all_goals first | exact a.up.up | exact b.up.up | exact c.up.up | exact a.up.up.up.up | exact b.up.up.up.up | exact c.up.up.up.up

theorem denseCode (a : T f) (b : T g) (c : R x) :
    U fun M s => ProductDense (f M s) (g M s) (x M s) := by
  unfold ProductDense; repeat' ucover1
  all_goals first | exact a.up.up.up | exact b.up.up.up | exact c.up.up.up | exact a.up.up.up.up | exact b.up.up.up.up | exact c.up.up.up.up

theorem fairCode (a : T f) (b : T g) (c : R x) :
    U fun M s => SitesOnly (f M s) (g M s) (x M s) ∧
      ProductOpen (f M s) (g M s) (x M s) ∧ FairBound (f M s) (g M s) (x M s) := by
  apply U.change ((sitesCode a b c).and ((openCode a b c).and (U.small c)))
  exact fun _ _ => ⟨fun ⟨k,p,d⟩ => ⟨k,p,(fair_iff k).mpr d⟩,
    fun ⟨k,p,d⟩ => ⟨k,p,(fair_iff k).mp d⟩⟩

end IU221FO.Syntax
