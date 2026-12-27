import IU11122BorelTests

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

/-- No two sufficiently late values can straddle any fixed nonzero
rational gap, including equality at either threshold. -/
def GapCauchy (V : ZFCModel.{0}) (L Q z : V.obj) :=
  ∀ q, V.mem q Q → ∀ r, V.mem r Q → RatLT V.toSets q r →
    ∃ i, V.mem i V.omega ∧ ∀ n m, V.mem n V.omega → V.mem m V.omega →
      ¬ V.mem n i → ¬ V.mem m i →
      StepTest V true L z q n ∨ StepTest V false L z r m

theorem gap_test (V : ZFCModel.{0}) (L Q z : V.obj) :
    GapCauchy V L Q z ↔ ∀ q, V.mem q Q → ∀ r, V.mem r Q → RatLT V.toSets q r →
      TailTest V true L V.omega z q ∨ TailTest V false L V.omega z r := by
  constructor
  · intro h q mq r mr l
    obtain ⟨i,mi,hh⟩ := h q mq r mr l
    by_cases e : ∃ n, V.mem n V.omega ∧ ¬ V.mem n i ∧ ¬ StepTest V true L z q n
    · obtain ⟨n,mn,ni,no⟩ := e
      exact .inr ⟨i,mi,fun m mm m' => (hh n m mn mm ni m').resolve_left no⟩
    exact .inl ⟨i,mi,fun n mn ni => Classical.byContradiction fun no => e ⟨n,mn,ni,no⟩⟩
  intro h q mq r mr l
  rcases h q mq r mr l with ⟨i,mi,t⟩|⟨i,mi,t⟩
  · exact ⟨i,mi,fun n _ mn _ ni _ => .inl (t n mn ni)⟩
  exact ⟨i,mi,fun _ m _ mm _ mi => .inr (t m mm mi)⟩

theorem obs_cauchy (lx : Lexicon V J A L) (bp : BorelProduct V J X b) (en : Enumerated V Q) :
    Observed V X b (GapCauchy V L Q) := by
  have sig := bp.2.1
  let gap : GroundRelation V := fun s q z => ∀ r, V.mem r (s 2) →
    RatLT V.toSets q r → TailTest V true (s 0) (s 1) z q ∨ TailTest V false (s 0) (s 1) z r
  have dg : InternallyCodedRelation V gap := by
    intro idx i z
    unfold gap
    repeat' first | apply dTailTest | apply dLt | apply D.atom | apply D.either |
      apply D.imp | apply D.every
  refine obs_congr (obs_all sig en dg (push L (push V.omega (V.env Q))) ?_)
    (fun z _ => (gap_test V L Q z).symm)
  intro q _
  let test : GroundRelation V := fun s r z => RatLT V.toSets (s 2) r →
    TailTest V true (s 0) (s 1) z (s 2) ∨ TailTest V false (s 0) (s 1) z r
  have dt : InternallyCodedRelation V test := by
    intro idx i z
    unfold test
    repeat' first | apply dTailTest | apply dLt | apply D.either | apply D.imp
  exact obs_all sig en dt (push L (push V.omega (V.env q))) (fun r _ =>
    obs_imp sig _ (obs_or sig (obs_tail lx bp true q) (obs_tail lx bp false r)))

theorem stream_tends (lk : ∀ n, V.mem n V.omega → Lookup V L e b n (V.app W n))
    (cy : Normalized V y) (lim : CutLimit V W y) : Tends V L (V.ordered e b) y := by
  constructor
  · intro q m
    obtain ⟨_,i,mi,h⟩ := (lim.1 q).mp m
    exact ⟨i,mi,fun n mn ni => ⟨_,_,_,rfl,lk _ mn,h n mn ni⟩⟩
  rintro r pr ⟨q,pq,nq,l⟩
  obtain ⟨i,mi,h⟩ := lim.2 r pr (fun mr => nq (cy.1.2.2 _ _ pq mr l))
  exact ⟨i,mi,fun n mn ni => ⟨_,_,_,rfl,lk _ mn,h n mn ni⟩⟩

/-- These are the two subbasic open ray preimages for the order topologies. -/
theorem inverse_continuous (iso : SignedMaps V S I f g) (cx : SignedCut V x) :
    ∃ t, V.mem t I ∧ ∀ y, V.mem y I →
      (LT V.toSets (V.app g y) x ↔ LT V.toSets y t) ∧
      (LT V.toSets x (V.app g y) ↔ LT V.toSets t y) := by
  have m := (iso.forward.2 _ ((iso.signed _).mpr cx)).1
  refine ⟨_,m,fun y my => ?_⟩
  have cy := normalized_interval iso.interval my
  have ct := normalized_interval iso.interval m
  have l := iso.inverse_increasing cy ct
  have h := iso.inverse_increasing ct cy
  rw [iso.left cx] at l h
  exact ⟨l,h⟩

end
end IU11122
