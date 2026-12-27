import IU11122CellMass

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

/-- The closed lower half-line at a nonnegative rational. -/
def ClosedLower (V : ZFCModel.{0}) (S a D e : V.obj) :=
  ∃ r t, r = V.ordered a D ∧ t = V.ordered V.empty r ∧
    ∀ y, V.mem y e ↔ V.mem y S ∧ ¬ V.mem t y

theorem dClosedLower (V : ZFCModel.{0}) (S a den e : Nat) :
    V.D (fun z => ClosedLower V (z S) (z a) (z den) (z e)) := by
  unfold ClosedLower
  repeat' first | apply D.orderedEq | apply D.both | apply D.some | apply D.every |
    apply D.atom | apply D.iff | apply D.neg | apply lifteq | apply tOrdered |
    apply tEmpty | apply tIndex

theorem closed_lower_iff {a D : N V} : ClosedLower V S a.val D.val e ↔
    ∀ y, V.mem y e ↔ V.mem y S ∧ ¬ V.mem (plusQ a D) y := by
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩; exact h
  exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem closed_lower_event (rc : Rays V S c) (a D : N V) :
    ∃ e, V.mem e c ∧ ClosedLower V S a.val D.val e := by
  obtain ⟨e,me,h⟩ := realize_observed rc.1 (obs_not rc.1 (obs_ray rc (plusQ a D)))
  exact ⟨e,me,closed_lower_iff.mpr h⟩

theorem closed_lower_next (pr : Probability V.toSets S c ν) (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    {a D : N V} (pD : 0 < D) (me : V.mem e c) (mt : V.mem t c) (mr : V.mem r c)
    (el : ClosedLower V S a.val D.val e) (tl : ClosedLower V S (a+1).val D.val t)
    (cr : Cell V S a D r) (we : Weight a D (V.app ν e)) (wr : Weight 1 D (V.app ν r)) :
    Weight (a+1) D (V.app ν t) := by
  have he := (closed_lower_iff (a := a) (D := D)).mp el
  have ht := (closed_lower_iff (a := a+1) (D := D)).mp tl
  have dis : Disjoint V.toSets e r :=
    fun y m h => ((he _).mp m).2 ((cr y).mp h).2.1
  have un : UnionOf V.toSets e r t := by
    intro y
    rw [ht y,he y,cr y]
    have low (my : V.mem y S) (h : V.mem (plusQ (a+1) D) y) : V.mem (plusQ a D) y :=
      ((hs _).mp my).2.2.2 _ _ (sign_plus _ pD) h
        ((lt_pp pD pD).mpr (times_lt (plus_incr a N.one_pos) pD))
    tauto
  have sum := pr.2.2.2.2.2.1 _ _ _ me mr dis un
  obtain ⟨z,w⟩ := low_set (a+1) D
  have sum' := weight_add pD we wr w
  have ce := pr.2.2.1 _ me
  have ct := pr.2.2.1 _ mt
  have cp := pr.2.2.1 _ mr
  have cz := weight_cut pD w
  have eq : V.app ν t = z := sub_eq (V := V)
    (add_mono ce cp ct ce cp cz sum sum' (fun _ h => h) (fun _ h => h))
    (add_mono ce cp cz ce cp ct sum' sum (fun _ h => h) (fun _ h => h))
  rw [eq];exact w

variable (fair : FairProduct V.toSets V.one j x b μ)
include fair

theorem closed_zero (ev : BinaryEval V x d S F) (law : PushLaw V x b μ c F ν)
    {D : N V} (pD : 0 < D) (me : V.mem e c)
    (he : ClosedLower V S (0 : N V).val D.val e) :
    Weight 0 D (V.app ν e) := by
  obtain ⟨u,_,_,nu,_,_,_,ext⟩ := extreme_codes fair ev
  have pre : Pre V.toSets x F e (V.singleton u) := by
    intro v
    rw [singleton_iff V.laws]
    by_cases mv : V.mem v x
    · have mf := (ev.graph.2 _ mv).1
      have cut := (ev.signed _).mp mf
      obtain ⟨_,hf,lim⟩ := ev.reads _ mv
      have le := low_end ev.dy hf lim 0
      rw [digit_start,ev.dy.start] at le
      rw [and_iff_right mv,(closed_lower_iff (a := 0) (D := D)).mp he _,and_iff_right mf,
        duplicate_plus cut pD N.one_pos (A := 0) (C := 0) (by rw [zero_mul,zero_mul]),le]
      exact ((ext v mv).1.symm.trans (extreme_iff ev mv).1)
    exact iff_of_false (fun eq => mv (eq.symm ▸ nu.1)) (fun k => mv k.1)
  obtain ⟨z,w⟩ := low_set 0 D
  rw [law _ _ me nu.2.1 pre,nu.2.2.1,← weight_zero pD w]
  exact w

end
end IU11122
