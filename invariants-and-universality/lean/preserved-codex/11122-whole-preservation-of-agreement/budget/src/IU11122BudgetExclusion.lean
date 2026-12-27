import IU11122GenericBudgetValidity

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
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

def SafeParameter (V : ZFCModel.{0}) (L q J h f y : V.obj) :=
  ∀ W, V.mem W L → WindowFires V f W y → ¬ BudgetViolation V q J h W

def ForbiddenEvent (V : ZFCModel.{0}) (x q J h f W e : V.obj) :=
  ∀ y, V.mem y e ↔ V.mem y x ∧ BudgetViolation V q J h W ∧ WindowFires V f W y

theorem dForbiddenEvent (V : ZFCModel.{0}) (x q J h f W e : Nat) :
    V.D (fun z => ForbiddenEvent V (z x) (z q) (z J) (z h) (z f) (z W) (z e)) := by
  unfold ForbiddenEvent
  repeat' first | apply dBudgetViolation | apply dWindowFires | apply D.atom | apply D.iff | apply D.every | apply D.both

theorem forbidden_measurable (sig : Sigma V.toSets x b)
    (mf : V.Map f V.omega b) (sw : V.sub W V.omega) (q J h : V.obj) :
    ∃ e, V.mem e b ∧ ForbiddenEvent V x q J h f W e := by
  let r : GroundRelation V := fun s i y => V.mem i (s 0) → Fired V (s 1) i y
  have dr : InternallyCodedRelation V r := by
    intro idx i y
    unfold r Fired
    int16410
  have obs := obs_all sig (enumerate_nat V) dr (push W (V.env f)) (by
    intro i mi
    exact obs_imp sig (V.mem i W) (show Observed V x b (Fired V f i) from
      ⟨_,(mf.2 _ mi).1,fun _ _ => (fired_iff mf mi).symm⟩))
  have all : Observed V x b (WindowFires V f W) :=
    obs_congr obs (fun _ _ => ⟨fun a i m => a i (sw _ m) m,fun a i _ => a i⟩)
  exact realize_observed sig (obs_and sig (obs_const sig (BudgetViolation V q J h W)) all)

theorem exclude_bad_patterns {L : V.obj} (alg : Algebra V j x b) (pr : Probability V.toSets x b μ)
    {G₀ : Set V.obj} (gen : Generic (randomOrder V.laws pr) G₀)
    (mf : V.Map f V.omega b) (sub : ∀ W, V.mem W L → V.sub W V.omega)
    (en : Enumerated V L)
    (valid : ∀ W, V.mem W L → (∀ i, V.mem i W → V.app f i ∈ G₀) →
      ¬ BudgetViolation V q J h W) :
    ∃ w ∈ G₀, V.mem w b ∧ ∀ y, V.mem y w ↔ V.mem y x ∧ SafeParameter V L q J h f y := by
  obtain ⟨e,me,onto⟩ := en
  obtain ⟨r,rel⟩ := V.relate L b (push x (push q (push J (push h (V.env f)))))
    (fun z => ForbiddenEvent V (z 2) (z 3) (z 4) (z 5) (z 6) (z 0) (z 1))
    (dForbiddenEvent V 5 6 7 8 9 0 1)
  change V.Rel L b r (ForbiddenEvent V x q J h f) at rel
  obtain ⟨g,mg,sel⟩ := select rel (fun W mw => forbidden_measurable pr.1 mf (sub _ mw) q J h)
  obtain ⟨d,md,cd⟩ := compose_internal me mg
  obtain ⟨u,mu,un⟩ := union_event pr.1 md
  have miss : u ∉ G₀ := by
    intro gu
    obtain ⟨i,mi,gi⟩ := (union_truth alg pr md un gen).mp gu
    rw [cd _ mi] at gi
    have mw := (me.2 _ mi).1
    have test := sel _ mw
    have pos : Positive V.toSets b μ (V.app g (V.app e i)) := gen.valid _ gi
    have ne : V.app g (V.app e i) ≠ V.empty := by
      intro eq
      exact pos.2 (by rw [eq]; exact pr.2.2.2.1)
    have bad : BudgetViolation V q J h (V.app e i) := by
      by_contra no
      exact ne (empty_bound (fun _ m => (no ((test _).mp m).2.1).elim))
    refine valid _ mw ?_ bad
    intro j mj
    have hn := sub _ mw _ mj
    exact lift_event V.laws pr gen gi (mf.2 _ hn).1 (agrees_sub V.laws pr
      (fun _ m => (fired_iff mf hn).mp (((test _).mp m).2.2 _ mj)))
  obtain ⟨w,dw⟩ := difference V.laws x u
  refine ⟨w,(filter_complement V.laws pr gen mu dw).mpr miss,
    pr.1.2.2.1 _ _ _ pr.1.2.1 mu dw,fun y => (dw y).trans (and_congr_right ?_)⟩
  intro mx
  constructor
  · intro no W mw fire bad
    obtain ⟨i,mi,eq⟩ := onto W mw
    refine no ((un _).mpr ⟨i,mi,?_⟩)
    rw [cd i mi,eq]
    exact (sel _ mw _).mpr ⟨mx,bad,fire⟩
  intro safe hit
  obtain ⟨i,mi,m⟩ := (un _).mp hit
  rw [cd _ mi] at m
  have mw := (me.2 _ mi).1
  obtain ⟨_,bad,fire⟩ := (sel _ mw _).mp m
  exact safe _ mw fire bad

end
end IU11122
