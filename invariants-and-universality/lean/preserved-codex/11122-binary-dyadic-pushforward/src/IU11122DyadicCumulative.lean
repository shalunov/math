import IU11122DyadicDistribution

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

def LowerMass (V : ZFCModel.{0}) (S c ν a D : V.obj) :=
  V.sub a D → ∃ e w, V.mem e c ∧ ClosedLower V S a D e ∧ V.atPair ν e w ∧
    ∀ q, V.mem q w ↔ Low V a D q

theorem dLowerMass (V : ZFCModel.{0}) (S c ν a den : Nat) :
    V.D (fun z => LowerMass V (z S) (z c) (z ν) (z a) (z den)) := by
  unfold LowerMass
  repeat' first | apply dClosedLower | apply dLow | apply D.sub | apply D.both | apply D.imp | apply D.some | apply D.every |
    apply D.atPair | apply D.atom | apply D.iff

theorem lower_mass_iff (pr : Probability V.toSets S c ν) (a D : N V) :
    LowerMass V S c ν a.val D.val ↔
      (a ≤ D → ∃ e, V.mem e c ∧ ClosedLower V S a.val D.val e ∧ Weight a D (V.app ν e)) := by
  obtain ⟨_,m⟩ := pr.2.1
  constructor
  · intro h le
    obtain ⟨e,w,me,he,ew,mass⟩ := h le
    exact ⟨e,me,he,by rw [map_at m ew]; exact mass⟩
  intro h le
  obtain ⟨e,me,he,we⟩ := h le
  exact ⟨e,_,me,he,(m.2 _ me).2,we⟩

variable (fair : FairProduct V.toSets V.one j x b μ)
include fair

/-- The cumulative pushforward law uses an internal induction over
the numerator. Every event is a signed rational closed lower ray. -/
theorem dyadic_cumulative (ev : BinaryEval V x d S F) (rc : Rays V S c)
    (pr : Probability V.toSets S c ν) (law : PushLaw V x b μ c F ν)
    (n a : N V) (le : a ≤ ev.dy.width n) :
    ∃ e t, V.mem e c ∧ ClosedLower V S a.val (ev.dy.width n).val e ∧
      V.mem t b ∧ Pre V.toSets x F e t ∧ V.app ν e = V.app μ t ∧
      Weight a (ev.dy.width n) (V.app ν e) := by
  let Dn := ev.dy.width n
  have ind := V.induct (push S (push c (push ν (V.env Dn.val)))) (fun z =>
    LowerMass V (z 1) (z 2) (z 3) (z 0) (z 4)) (dLowerMass V 1 2 3 0 4)
  have alln : ∀ k, V.mem k V.omega → LowerMass V S c ν k Dn.val := by
    apply ind
    · apply (lower_mass_iff pr 0 Dn).mpr
      intro _
      obtain ⟨e,me,he⟩ := closed_lower_event rc 0 Dn
      exact ⟨e,me,he,closed_zero fair ev law (ev.dy.pos n) me he⟩
    intro k mk ih
    let i : N V := ⟨k,mk⟩
    change LowerMass V S c ν (V.succ i.val) Dn.val
    rw [← next_val]
    apply (lower_mass_iff pr (i+1) Dn).mpr
    intro h
    have l := step_le.mp h
    obtain ⟨e,me,he,we⟩ := (lower_mass_iff pr i Dn).mp ih l.le
    obtain ⟨t,mt,ht⟩ := closed_lower_event rc (i+1) Dn
    obtain ⟨r,_,_,_,_,_,mr,cr,_,_,_,_,_,_,_,_,_,_,_,wr⟩ := dyadic_cell_law fair ev rc law n i l
    exact ⟨t,mt,ht,closed_lower_next pr ev.signed (ev.dy.pos n) me mt mr he ht cr we wr⟩
  obtain ⟨e,me,he,we⟩ := (lower_mass_iff pr a Dn).mp (alln _ a.num) le
  obtain ⟨t,mt,pre⟩ := (binary_meas fair ev rc).2 _ me
  exact ⟨e,t,me,he,mt,pre,law _ _ me mt pre,we⟩

end
end IU11122
