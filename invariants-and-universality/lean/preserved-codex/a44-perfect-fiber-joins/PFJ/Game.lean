import PFJ.GameDet
import PFJ.Bridge
import PFJ.RelativeCode

/-! A coordinate version of Liu's game. I names one input bit and a
coordinate. II's answer must agree with a common lower real there if
I is to win. The second coordinate of II's move is ignored. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Classical Topology
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41 Martin.Computability

namespace PFJ.Game

abbrev M := Bool × ℕ
abbrev Hist := List (M × M)
abbrev Moves := ℕ → M
abbrev Step := ℕ → Hist → M × M

def history (p : Step) : ℕ → Hist
  | 0 => []
  | n+1 => history p n ++ [p n (history p n)]

def first (p : Step) (n : ℕ) := (p n (history p n)).1
def second (p : Step) (n : ℕ) := (p n (history p n)).2

theorem hist_eq (p : Step) (n : ℕ) :
    history p n = List.ofFn (fun i : Fin n => (first p i, second p i)) := by
  induction n with
  | zero => simp [history]
  | succ n ih => rw [history,List.ofFn_succ',List.concat_eq_append]; exact congrArg (fun l => l ++ [p n (history p n)]) ih

def bits (x : Moves) : Cantor := fun n => (x n).1

def payoff (f : Cantor → Cantor) : Set (Moves × Moves) :=
  {p | ∃ z : Cantor, ActualTuringLe z (f (pair (bits p.1) (bits p.2))) ∧
    ∀ n, z (p.1 n).2 = (p.2 n).1}

theorem payoff_borel {f : Cantor → Cantor} (hf : Measurable f) : MeasurableSet (payoff f) := by
  let F : Moves × Moves → Cantor := fun p => f (pair (bits p.1) (bits p.2))
  have cb : Continuous bits := continuous_pi fun n => (continuous_apply n).fst
  have hm : Measurable F :=
    hf.comp (cont_pair (cb.comp continuous_fst) (cb.comp continuous_snd)).measurable
  have he : payoff f = ⋃ c : OracleCode, {p | ActualTuringLe (tapeOf c (F p)) (F p)} ∩
      ⋂ n : ℕ, {p | tapeOf c (F p) (p.1 n).2 = (p.2 n).1} := by
    ext p
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨c,hc⟩ := tapeOf_covers (x := z) (y := F p) hz
      exact Set.mem_iUnion.mpr ⟨c,by simp only [Set.mem_ofPred_eq,hc]; exact hz,Set.mem_iInter.mpr
        (fun n => by simp only [Set.mem_ofPred_eq,hc]; exact h n)⟩
    · intro h
      obtain ⟨c,hc,hs⟩ := Set.mem_iUnion.mp h
      exact ⟨_,hc,fun n => Set.mem_iInter.mp hs n⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro c
  have ht := (tapeOf_measurable c).comp hm
  refine (reduce_borel ht hm).inter (MeasurableSet.iInter fun n => ?_)
  have ha : Measurable (fun p : Moves × Moves => (p.1 n).2) :=
    ((measurable_pi_apply n).comp measurable_fst).snd
  have hb : Measurable (fun p : Moves × Moves => (p.2 n).1) :=
    ((measurable_pi_apply n).comp measurable_snd).fst
  have ha' : Measurable (fun p : Moves × Moves => tapeOf c (F p) (p.1 n).2) := by
    have hv : Measurable (fun q : ℕ × Cantor => q.2 q.1) :=
      measurable_from_prod_countable_right (fun i => measurable_pi_apply i)
    exact hv.comp (ha.prodMk ht)
  exact measurableSet_eq_fun ha' hb

theorem bit_near (x : Cantor) (n : ℕ) : ∀ᶠ u in 𝓝 x, u n = x n :=
  (continuous_apply n).continuousAt ((isOpen_discrete {x n}).mem_nhds rfl)

theorem hist_near (p : Cantor → Step) (t : Cantor)
    (h : ∀ n r, ∀ᶠ u in 𝓝 t, p u n r = p t n r) (n : ℕ) :
    ∀ᶠ u in 𝓝 t, history (p u) n = history (p t) n := by
  induction n with
  | zero => exact Eventually.of_forall (fun _ => rfl)
  | succ n ih =>
    filter_upwards [ih,h n (history (p t) n)] with u hu he
    rw [history,history,hu,he]

theorem move_near (p : Cantor → Step) (t : Cantor)
    (h : ∀ n r, ∀ᶠ u in 𝓝 t, p u n r = p t n r) (n : ℕ) :
    ∀ᶠ u in 𝓝 t, p u n (history (p u) n) = p t n (history (p t) n) := by
  filter_upwards [hist_near p t h n,h n (history (p t) n)] with u hu he
  rw [hu,he]

def reply (σ : Hist → M) (y : Cantor) : Step := fun n r => (σ r,(y n,0))

theorem first_continuous (σ : Hist → M) : Continuous (fun y => bits (first (reply σ y))) := by
  apply continuous_pi
  intro n
  apply continuous_iff_continuousAt.mpr
  intro t
  have h : ∀ m r, ∀ᶠ u in 𝓝 t, reply σ u m r = reply σ t m r := by
    intro m r
    filter_upwards [bit_near t m] with u hu
    simp only [reply,hu]
  rw [ContinuousAt,nhds_discrete Bool,tendsto_pure]
  exact (move_near _ _ h n).mono fun _ he => congrArg (fun p => p.1.1) he

theorem unique_reply (σ : Hist → M) (z y w : Cantor)
    (hy : ∀ n, z (first (reply σ y) n).2 = y n)
    (hw : ∀ n, z (first (reply σ w) n).2 = w n) : y = w := by
  have he : ∀ n, history (reply σ y) n = history (reply σ w) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hb : y n = w n := (hy n).symm.trans
        ((congrArg (fun r => z (σ r).2) ih).trans (hw n))
      rw [history,history,ih]
      simp only [reply,hb]
  exact funext fun n => (hy n).symm.trans ((congrArg (fun r => z (σ r).2) (he n)).trans (hw n))

end PFJ.Game
