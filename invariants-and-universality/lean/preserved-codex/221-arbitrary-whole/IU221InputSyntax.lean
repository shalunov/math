import IU221DegreeSyntax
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

theorem finiteCode (a : T f) : U fun M s => FiniteIn M (f M s) := by
  unfold FiniteIn; unif
  exact a.up.up.up

theorem numberedCode (a : T f) (b : T g) :
    U fun M s => Numbered M (f M s) (g M s) := by
  unfold Numbered; unif
  all_goals first | exact a.up | exact b.up | exact a.up.up | exact b.up.up

theorem countCode (a : T f) : U fun M s => CountableIn M (f M s) := by
  unfold CountableIn; apply U.ex
  exact numberedCode a.up (T.at 0)

theorem partitionCode (a : T f) : U fun M s => Partition M (f M s) := by
  unfold Partition
  repeat' first | with_reducible apply countCode | unif1
  all_goals first | exact a.up | exact a.up.up | exact a.up.up.up

theorem degreesCode (a : T f) (b : T g) :
    U fun M s => DegreesAt M (f M s) (g M s) := by
  unfold DegreesAt ArrayOf
  repeat' first | with_reducible apply degCode | unif1
  all_goals first | exact a.up | exact b.up | exact a.up.up | exact b.up.up

theorem intoCode (a : T f) (b : T g) (c : T h) :
    U fun M s => Into M (f M s) (g M s) (h M s) := by
  unfold Into
  repeat' first | with_reducible apply degreesCode | unif1
  all_goals first | exact a.up | exact b.up | exact c.up | exact a.up.up | exact b.up.up | exact c.up.up

theorem rowsCode (a : T f) (b : T g) :
    U fun M s => IU222FO.Rows M (f M s) (g M s) := by
  unfold IU222FO.Rows ArrayOf IU222FO.row; unif
  all_goals first | exact a.up | exact b.up | exact a.up.up | exact b.up.up

theorem drawCode (a : T f) (b : T g) (c : T h) :
    T fun M s => draw M (f M s) (g M s) (h M s) := by
  apply T.pick (r:=fun M s => ArrayOf M (f M s)
    (fun j => degree (X M (g M s) (h M s) j))) T.empty
  unfold ArrayOf X IU222FO.row
  repeat' first | with_reducible apply degCode | with_reducible apply joinCode | unif1
  all_goals first | exact a.up.up.up | exact b.up.up.up | exact c.up.up.up

theorem retainCode (a : T f) (b : T g) :
    T fun M s => retain M (f M s) (g M s) := by
  apply T.pick (r:=fun M s => ArrayOf M (f M s) (read M (g M s))) T.empty
  unfold ArrayOf; unif
  all_goals first | exact a.up.up.up | exact b.up.up.up

theorem sampleCode (a : T f) (b : T g) (c : R x) :
    T fun M s => sample (f M s) (g M s) (x M s) := by
  apply T.pick (r:=fun M s => ArrayOf M (f M s)
    (fun z => (stripe (x M s) (serial M (g M s) z)).v)) T.empty
  unfold ArrayOf serial
  repeat' first | with_reducible apply stripeCode | unif1
  all_goals first | exact a.up.up.up | exact b.up.up.up | exact c.up.up.up

end IU221FO.Syntax
