import DDClosed
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

theorem closed_eval {X I : Type} [TopologicalSpace X] [TopologicalSpace I]
    [Finite I] [T2Space I] {f : X → I} (hf : Continuous f) {p : X → I → Prop}
    (hp : ∀ i, IsClosed {x | p x i}) : IsClosed {x | p x (f x)} := by
  have h : {x | p x (f x)} = {x | ∃ i, f x = i ∧ p x i} := by simp
  rw [h]
  exact some_closed fun i => and_closed (isClosed_eq hf continuous_const) (hp i)

variable (T : Trees) (e : Tolerances)

abbrev HistoryTape := Tape Letter × (∀ n, Row T n)

def carries (x : Tape Letter) (n : ℕ) (p : Row T (n+1)) (k : Row T n) :=
  centered x (twisted T e (n+1) p) (widthAt T e (n+1)) ∧
  ∃ (c : Fin (number T e n)) (i : (DualGauge.actual T e n).Time),
    nearOrigin T e x p c ∧ older T e n p (finProdFinEquiv (c,i)) = k

theorem link_closed (n : ℕ) :
    IsClosed {z : HistoryTape T | linkAt T e z.1 z.2 n} := by
  refine closed_eval (p:=fun z j => carries T e z.1 n j (z.2 n))
    ((continuous_apply (n+1)).comp continuous_snd) fun j => ?_
  refine closed_eval (p:=fun z k => carries T e z.1 n j k)
    ((continuous_apply n).comp continuous_snd) fun k => ?_
  have hh : IsClosed {x | carries T e x n j k} :=
    and_closed (centered_closed _ _) (some_closed fun c => some_closed fun i =>
      and_closed (near_closed T e j c) (fixed_closed _))
  exact hh.preimage continuous_fst

def chain (N h : ℕ) (z : HistoryTape T) :=
  ∀ n, N ≤ n → n < h → linkAt T e z.1 z.2 n

def finitePaths (N h : ℕ) : Set (Tape Letter) :=
  {x | ∃ j, chain T e N h (x,j)}

theorem chain_closed (N h : ℕ) : IsClosed {z | chain T e N h z} :=
  all_closed fun n => all_closed fun _ => all_closed fun _ => link_closed T e n

theorem finite_closed (N h : ℕ) : IsClosed (finitePaths T e N h) := by
  have he : finitePaths T e N h = Prod.fst '' {z | chain T e N h z} := by
    ext x
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨(x,j),hj,rfl⟩
    rintro ⟨⟨y,j⟩,hy,rfl⟩
    exact ⟨j,hy⟩
  rw [he]
  exact ((chain_closed T e N h).isCompact.image continuous_fst).isClosed

theorem chains_path {x : Tape Letter} {N : ℕ} (hx : ∀ h, x ∈ finitePaths T e N h) :
    paths T e x := by
  let S (h : ℕ) := {j | chain T e N h (x,j)}
  have hc (h : ℕ) : IsClosed (S h) :=
    (chain_closed T e N h).preimage (continuous_const.prodMk continuous_id)
  have hd (h : ℕ) : S (h+1) ⊆ S h :=
    fun _ hj n hn hn' => hj n hn (by omega)
  obtain ⟨j,hj⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hd hx (hc 0).isCompact hc
  refine ⟨j,eventually_atTop.2 ⟨N,fun n hn => ?_⟩⟩
  exact mem_iInter.1 hj (n+1) n hn (by omega)

end ToralAbC.Nested.Descent.Shift.Paired
