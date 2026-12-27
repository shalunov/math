import D8111Uniform

/-! Coded counterplays for each actual internal strategy. The role
True denotes the first mover (the ban player). -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

def follows (side : Prop) (s : Fn M) (p : Plays M) :=
  ∀ n, if side then p.1.val n = s (cp n (history p.1.val p.2.val n))
    else p.2.val n = s (cp (cp n (history p.1.val p.2.val n)) (p.1.val n))
def counter (W : M.obj) (side : Prop) (s : Fn M) (p : Plays M) :=
  follows side s p ∧ ¬(WinSet M W p ↔ side)

theorem followD (side : Prop) {f : Fn M} (u : Inside f) (v : V A a) :
    D A (fun z => follows side f (playAt M (a z))) := by
  let p := FnV.rd (fstD v)
  let q := FnV.rd (sndD v)
  let n := Num.norm (V.last A)
  let t := n.cp (Num.history p.up q.up n)
  apply D.allN
  by_cases e : side
  · simp only [ite_eq_left e]
    exact (p.up.call n).eq ((FnV.fixed u).call t)
  simp only [ite_eq_right e]
  exact (q.up.call n).eq ((FnV.fixed u).call (t.cp (p.up.call n)))

theorem follows_closed (side : Prop) (s : Fn M) :
    (plays M).IsOpen (fun p => ¬follows side s p) := by
  intro p g
  unfold follows at g
  obtain ⟨n,h⟩ := Classical.not_forall.mp g
  refine ⟨S n,fun q e v => h ?_⟩
  have d := (history_exact p.1.2 p.2.2 q.1.2 q.2.2 n).mpr
    fun i l => ⟨e.1 i (trans l (next _)),e.2 i (trans l (next _))⟩
  rw [d,e.1 n (next n),e.2 n (next n)]
  exact v n

theorem follows_code (dc : DC M) (side : Prop) {s : Fn M} (u : Inside s) :
    Coded (playBasis M) (follows side s) := by
  let P := fun z => ¬follows side s (playAt M z)
  have d : D (base M) P := (followD side u (V.root M)).neg
  have o : (plays M).IsOpen ((plays M).test (event P)) := by
    have h : (plays M).test (event P) = (fun p => ¬follows side s p) := by
      funext p
      apply propext
      refine (event_at d p).trans ?_
      unfold P addr
      exact not_congr (Iff.of_eq (congrArg (follows side s) (play_fix p)))
    rw [h]
    exact follows_closed _ _
  apply coded_congr (playBasis M) (coded_neg _ (coded_open _ dc (event P) o))
  intro p
  exact not_not.symm.trans (not_congr ((event_at d p).trans
    (not_congr (Iff.of_eq (congrArg (follows side s) (play_fix p))))).symm)

theorem counter_code (dc : DC M) {W : M.obj} (b : (plays M).Borel (WinSet M W))
    (side : Prop) {s : Fn M} (u : Inside s) :
    HasEvaluation (playBasis M) (counter W side s) := by
  have k := extract (playBasis M) dc b
  apply (coded_iff_evaluation _ _).mp
  apply coded_and _ (follows_code dc side u)
  by_cases e : side
  · exact coded_congr _ (coded_neg _ k) fun p => by simp only [e,iff_true]
  exact coded_congr _ k fun p => by simp only [e,iff_false,not_not]

theorem wins_iff_empty (W : M.obj) (side : Prop) :
    Wins M W side ↔ ∃ s, Inside s ∧ ∀ p, ¬ counter W side s p := by
  constructor
  · rintro ⟨s,u,g⟩
    exact ⟨s,u,fun p h => h.2 (g _ _ p.1.2 p.2.2 h.1)⟩
  rintro ⟨s,u,g⟩
  exact ⟨s,u,fun p q a b e => not_not.mp fun h => g (⟨p,a⟩,⟨q,b⟩) ⟨e,h⟩⟩

end IU8111DC
