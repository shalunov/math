import IU1853FrontFailure
import IU1853FiniteStemDecisions

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- The alternatives required by the second fusion in Lemma 4.35,
with an explicit acceptance case to preserve decisions on subtrees. -/
def StepDecision (O : Set Tree) (m : ℕ) (a : Set BinNode) (T : Tree) : Prop :=
  Accept O m a T ∨ ∀ S, Subtree S T → approx m S = a →
    Reject O (m+1) (approx (m+1) S) T

theorem step_persistent (O : Set Tree) : Persistent (StepDecision O) := by
  intro m a T U h hu
  rcases h with ha|hr
  · exact Or.inl (accept_persistent O ha hu)
  · exact Or.inr fun S hs eq => reject_persistent O (hr S (hs.trans hu) eq) hu

theorem depth_increases {m d : ℕ} {S T : Tree} (h : AtDepth m d S T) :
    ∃ e, d < e ∧ AtDepth (m+1) e S T := by
  obtain ⟨hs,R,rfl,rfl⟩ := h
  exact ⟨depth R (m+1),Nat.lt_succ_of_le (depth_le_height R m),hs,R,rfl,rfl⟩

/-- Lemma 4.34, in the direction that exhibits the missing partition.
If one cannot decide a stem or propagate its rejection, coloring
the extensions by acceptance produces an actual bad frontier. -/
theorem front_failure_of_unattainable {O : Set Tree} {n : ℕ}
    (h : ¬ Attainable (StepDecision O) n) : FrontFailure := by
  classical
  unfold Attainable at h
  push Not at h
  obtain ⟨m,d,S,T,_,hs,hbad⟩ := h
  obtain ⟨W,hw,hdec⟩ := decide_all_stems O d T
  obtain ⟨X,hx,hagree⟩ := agree_at_depth hs hw
  let c (a : Set BinNode) := decide (Accept O (m+1) a W)
  refine ⟨m,X,c,?_⟩
  rintro ⟨V,hv,b,hb⟩
  obtain ⟨_,R,he,hd⟩ := depth_congr hx (hv.1.trans hx.1) hv.2
  obtain ⟨Y,hy,hY⟩ := amalgamate W R m
  rw [hd] at hy
  rw [← he] at hY
  apply hbad Y (hy.trans hw)
  have ha : approx m V = approx m S := (hv.2.trans hagree).approx_eq
  have hr (Z : Tree) (hz : Subtree Z Y) (eq : approx m Z = approx m S) : Refines m Z V := by
    have hag := approx_eq_iff.1 (eq.trans ha.symm)
    exact ⟨hY Z hz hag,hag⟩
  cases b with
  | true =>
    left
    intro Z hz eq
    have acc : Accept O (m+1) (approx (m+1) Z) W := of_decide_eq_true (hb Z (hr Z hz eq))
    exact acc Z (hz.trans hy.1) rfl
  | false =>
    right
    intro Z hz eq
    have hzX : Agree m Z X := (approx_eq_iff.1 eq).trans hagree.symm
    have hzW := depth_congr hx (hz.trans hy.1) hzX
    obtain ⟨e,hle,hdepth⟩ := depth_increases hzW
    have hno : ¬ Accept O (m+1) (approx (m+1) Z) W :=
      of_decide_eq_false (hb Z (hr Z hz eq))
    exact reject_persistent O ((hdec _ e Z hle.le hdepth).resolve_left hno) hy.1

#print axioms step_persistent
#print axioms depth_increases
#print axioms front_failure_of_unattainable

end InvariantsUniversality.Return.CountableSeparation.Milliken
