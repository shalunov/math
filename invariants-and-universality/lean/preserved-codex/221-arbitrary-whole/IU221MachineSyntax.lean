import J821Sentence
import IU221Whole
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

theorem powSet (t : T f) : T fun M s => M.power (f M s) :=
  T.byMem (r:=fun M s x => M.sub x (f M s)) (U.sub (T.at 0) t.up) (fun M _ => M.power_spec _)

theorem condN (a : B i) (b : B j) {p : ∀ M : Model.{u}, E M → Prop} (d : U p) :
    B fun M s => if p M s then i M s else j M s := by
  unfold B; simp only [apply_ite N.v]; exact T.ite d a.v b.v

theorem fn_eq {M : Model.{u}} (a b : Fn M) :
    a = b ↔ ∀ n, a n = b n := ⟨congrFun,funext⟩

syntax "unif1" : tactic
macro_rules
 | `(tactic| unif1) => `(tactic| first
   | with_reducible apply U.and
   | with_reducible apply U.or
   | with_reducible apply U.neg
   | with_reducible apply U.imp
   | with_reducible apply U.iff
   | with_reducible apply U.all
   | with_reducible apply U.allN
   | with_reducible apply U.allR
   | with_reducible apply U.ex
   | with_reducible apply U.exN
   | with_reducible apply U.exR
   | with_reducible apply U.sub
   | with_reducible apply U.graph
   | with_reducible apply B.eq
   | with_reducible apply B.lt
   | with_reducible apply B.le
   | with_reducible apply T.mem
   | with_reducible apply T.eq
   | with_reducible apply T.ord
   | with_reducible apply T.read
   | with_reducible apply B.v
   | with_reducible apply R.v
   | with_reducible apply R.view
   | with_reducible apply T.omega
   | with_reducible apply T.empty
   | with_reducible apply powSet
   | with_reducible apply B.val
   | with_reducible apply B.cp
   | with_reducible apply B.s
   | with_reducible apply B.lo
   | with_reducible apply B.hi
   | with_reducible apply B.norm
   | with_reducible apply B.bit
   | with_reducible apply B.plus
   | with_reducible apply B.zero
   | with_reducible apply B.one
   | with_reducible apply condN
   | with_reducible apply B.iter
   | exact T.at _ | assumption)
macro "unif" : tactic => `(tactic| repeat' unif1)

theorem instruction (a : R x) (b : T f) (c : T w) :
    U fun M s => Instruction (bit (x M s)) (w M s) (val M (f M s)) := by
  simp only [Instruction,rearrange3,rearrange2,exTable,fn_eq,id_eq,ne_eq]
  unif
  all_goals first | exact a.up | exact a.up.up | exact a.up.up.up | exact a.up.up.up.up | exact a.up.up.up.up.up | exact a.up.up.up.up.up.up | exact a.up.up.up.up.up.up.up | exact a.up.up.up.up.up.up.up.up | exact a.up.up.up.up.up.up.up.up.up | exact a.up.up.up.up.up.up.up.up.up.up | exact b.up | exact b.up.up | exact b.up.up.up | exact b.up.up.up.up | exact b.up.up.up.up.up | exact b.up.up.up.up.up.up | exact b.up.up.up.up.up.up.up | exact b.up.up.up.up.up.up.up.up | exact b.up.up.up.up.up.up.up.up.up | exact b.up.up.up.up.up.up.up.up.up.up | exact c.up | exact c.up.up | exact c.up.up.up | exact c.up.up.up.up | exact c.up.up.up.up.up | exact c.up.up.up.up.up.up | exact c.up.up.up.up.up.up.up | exact c.up.up.up.up.up.up.up.up | exact c.up.up.up.up.up.up.up.up.up | exact c.up.up.up.up.up.up.up.up.up.up

end IU221FO.Syntax
