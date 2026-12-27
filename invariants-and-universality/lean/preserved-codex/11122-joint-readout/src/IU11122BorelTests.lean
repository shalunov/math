import IU11122ProductTopology

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

theorem obs_tail (lx : Lexicon V J A L) (bp : BorelProduct V J X b)
    (up : Bool) (q : V.obj) :
    Observed V X b (fun z => TailTest V up L V.omega z q) := by
  have sig := bp.2.1
  have nat := enumerate_nat V
  let rel : GroundRelation V := fun s i z => ∀ n, V.mem n (s 0) →
    ¬ V.mem n i → StepTest V up (s 1) z (s 2) n
  have dr : InternallyCodedRelation V rel := by
    intro idx i z
    unfold rel
    repeat' first | apply dStepTest | apply D.atom | apply D.neg | apply D.imp | apply D.every
  refine obs_some sig nat dr (push V.omega (push L (V.env q))) ?_
  intro i _
  let test : GroundRelation V := fun s n z => ¬ V.mem n (s 0) → StepTest V up (s 1) z (s 2) n
  have dt : InternallyCodedRelation V test := by
    intro idx i z
    unfold test
    repeat' first | apply dStepTest | apply D.atom | apply D.neg | apply D.imp
  exact obs_all sig nat dt (push i (push L (V.env q)))
    (fun n hn => obs_imp sig _ (obs_step lx bp up q hn))

theorem obs_lower (lx : Lexicon V J A L) (bp : BorelProduct V J X b)
    (en : Enumerated V Q) (q : V.obj) :
    Observed V X b (fun z => Lower V L V.omega Q z q) := by
  have sig := bp.2.1
  let rel : GroundRelation V := fun s r z =>
    RatLT V.toSets (s 0) r ∧ TailTest V true (s 1) (s 2) z r
  have dr : InternallyCodedRelation V rel := fun idx i z =>
    (dLt V (idx 0) i).both (dTailTest V true (idx 1) (idx 2) z i)
  exact obs_and sig (obs_const sig _) (obs_some sig en dr (push q (push L (V.env V.omega)))
    (fun r _ => obs_and sig (obs_const sig _) (obs_tail lx bp true r)))

theorem obs_pass (lx : Lexicon V J A L) (bp : BorelProduct V J X b)
    (en : Enumerated V Q) (o : V.obj) :
    Observed V X b (fun z => Pass V L V.omega Q o z) := by
  have sig := bp.2.1
  let lo : GroundRelation V := fun s q z => Lower V (s 0) (s 1) (s 2) z q
  have dl : InternallyCodedRelation V lo := fun idx i z =>
    dLower V (idx 0) (idx 1) (idx 2) z i
  have low := obs_some sig en dl (push L (push V.omega (V.env Q)))
    (fun q _ => obs_lower lx bp en q)
  let hi : GroundRelation V := fun s q z => V.mem q (s 0) ∧ TailTest V false (s 1) (s 2) z q
  have dh : InternallyCodedRelation V hi := fun idx i z =>
    (D.atom V i (idx 0)).both (dTailTest V false (idx 1) (idx 2) z i)
  have high := obs_some sig en dh (push o (push L (V.env V.omega)))
    (fun q _ => obs_and sig (obs_const sig _) (obs_tail lx bp false q))
  refine obs_and sig low (obs_and sig high ?_)
  let gap : GroundRelation V := fun s q z => ∀ r, V.mem r (s 2) →
    RatLT V.toSets q r → TailTest V true (s 0) (s 1) z q ∨ TailTest V false (s 0) (s 1) z r
  have dg : InternallyCodedRelation V gap := by
    intro idx i z
    unfold gap
    repeat' first | apply dTailTest | apply dLt | apply D.atom | apply D.either |
      apply D.imp | apply D.every
  refine obs_all sig en dg (push L (push V.omega (V.env Q))) ?_
  intro q _
  let test : GroundRelation V := fun s r z => RatLT V.toSets (s 2) r →
    TailTest V true (s 0) (s 1) z (s 2) ∨ TailTest V false (s 0) (s 1) z r
  have dt : InternallyCodedRelation V test := by
    intro idx i z
    unfold test
    repeat' first | apply dTailTest | apply dLt | apply D.either | apply D.imp
  exact obs_all sig en dt (push L (push V.omega (V.env q))) (fun r _ =>
    obs_imp sig _ (obs_or sig (obs_tail lx bp true q) (obs_tail lx bp false r)))

end
end IU11122
