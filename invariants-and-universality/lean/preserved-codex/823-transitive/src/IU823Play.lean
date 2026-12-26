import IU823Payoff
import IU823History
open ZFSet (pair)
open IU1082 (nat)
noncomputable section
namespace IU823
universe u v w
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β}
variable {n m : α → ℕ}
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
set_option maxHeartbeats 260000
set_option maxRecDepth 2048
universe k
variable {δ : Type k} {o f g : δ → Baire}


theorem Wins.response {W : U} (Z : TransitiveZF M) {i : ℕ} (hs : Wins M W i) :
    ∃ s, seqCode s ∈ M ∧ Winner M W i s := by
  obtain ⟨s,hm,tot,win⟩ := hs
  refine ⟨respond s, internal_response Z hm,fun p hp hf => win p hp ?_⟩
  intro n hn
  have ex : ∃ k, Act s (tab n p) k := by
    unfold Act
    rw [prefix_tab]
    exact (tot n hn (fun j => p j.val)).exists
  have h := (respond_eq (s:=s) (w:=tab n p) (k:=p n)).mp (hf n hn).symm
  have he := (h.resolve_right (fun h' => h'.2 ex)).1
  unfold Act at he
  rwa [prefix_tab] at he

-- Two moves per round. Histories contain the actual moves of both players.
structure Rounds (H a b : Baire) : Prop where
  zero : H 0 = 0
  next : ∀ n, H (n+1) = push (push (H n) (a n)) (b n)

def run (H : Baire) : Baire := fun i => get (H (i+1)) i

theorem C.run (h : C o f) : C o (fun a => IU823.run (f a)) :=
  (h.ap C.id.succ).get C.id

namespace Rounds
variable {H a b : Baire} (h : Rounds H a b)
include h

theorem length (n : ℕ) : size (H n) = n+n := by
  induction n with
  | zero => rw [h.zero,size_zero]
  | succ n ih => rw [h.next,size_push,size_push,ih]; omega

theorem pre {m n : ℕ} (hm : m ≤ n) : Pre (H m) (H n) := by
  induction hm with
  | refl => exact Pre.refl _
  | step hj ih =>
    refine ih.trans ?_
    rw [h.next]
    refine ⟨by simp; omega,fun i hi => ?_⟩
    rw [get_push_lt _ _ (by rw [size_push]; omega),get_push_lt _ _ hi]

theorem at_round {n i : ℕ} (hi : i < n+n) : run H i = get (H n) i := by
  unfold run
  rcases le_total (i+1) n with l|l
  · exact (h.pre l).2 i (by rw [h.length]; omega)
  · exact ((h.pre l).2 i (by rw [h.length]; omega)).symm

theorem first (n : ℕ) : run H (n+n) = a n := by
  rw [h.at_round (n:=n+1) (by omega), h.next,
    get_push_lt _ _ (by rw [size_push,h.length]; omega)]
  exact (h.length n) ▸ get_push (H n) (a n)

theorem second (n : ℕ) : run H (n+n+1) = b n := by
  rw [h.at_round (n:=n+1) (by omega), h.next]
  simpa only [size_push,h.length] using get_push (push (H n) (a n)) (b n)

theorem header (n : ℕ) : tab (n+n) (run H) = H n := by
  induction n with
  | zero => exact h.zero.symm
  | succ n ih =>
    rw [show n+1+(n+1) = n+n+1+1 by omega]
    change push (push (tab (n+n) (run H)) _) _ = _
    rw [h.first,h.second,ih,h.next]

theorem followI {s : Baire} (e : ∀ n, s (H n) = a n) : Follows s 0 (run H) := by
  intro n he
  obtain ⟨k,rfl⟩ : ∃ k, n = k+k := ⟨n/2,by omega⟩
  rw [h.header,h.first,e]

theorem followII {s : Baire} (e : ∀ n, s (push (H n) (a n)) = b n) :
    Follows s 1 (run H) := by
  intro n he
  obtain ⟨k,rfl⟩ : ∃ k, n = k+k+1 := ⟨n/2,by omega⟩
  change s (push (tab (k+k) (run H)) (run H (k+k))) = _
  rw [h.header,h.first,h.second,e]

theorem word (n : ℕ) : concat (run H) (n+1+(n+1)) =
    cat (cat (concat (run H) (n+n)) (block (a n))) (block (b n)) := by
  rw [show n+1+(n+1) = n+n+1+1 by omega,concat_succ,concat_succ,h.first,h.second]

theorem answer (n : ℕ) : witness (run H) n = label (b n) := by
  unfold witness; rw [h.second]

end Rounds

-- Keep computations inside the supplied structures, for a fixed numerical oracle.
abbrev Can (p q : Baire) := C (fun _ : ℕ => p) (fun _ => q)

theorem seq_bit (Z : TransitiveZF M) {x : Tape} (hx : IU1082.real x ∈ M) : seqCode (bit x) ∈ M :=
  ((V.const (A:=N Z) hx).toBit (x:=fun _ => x)).memM 0

theorem real_bit (Z : TransitiveZF M) {x : Tape} (hx : seqCode (bit x) ∈ M) : IU1082.real x ∈ M :=
  (V.ofBit (A:=N Z) (x:=fun _ => x) (V.const hx)).memM 0

theorem Can.mem {p q : Baire} (h : Can p q) (Z : TransitiveZF M) (hp : seqCode p ∈ M) :
    seqCode q ∈ M := compute_mem Z hp h
theorem Can.real {p : Baire} {x : Tape} (h : Can p (bit x)) (Z : TransitiveZF M)
    (hp : seqCode p ∈ M) : IU1082.real x ∈ M := real_bit Z (h.mem Z hp)
theorem Can.le {x y : Tape} (h : Can (bit x) (bit y)) : ActualTuringLe y x := h.recIn 0

theorem can_of_le {x y : Tape} (h : ActualTuringLe y x) : Can (bit x) (bit y) := by
  obtain ⟨c,hc⟩ := (InvariantsUniversality.InvariantChoice.FiniteSlices.compilesTape_iff_actual_recursiveIn
    y x).mpr h
  exact ⟨c,fun _ i => hc i⟩

theorem can_respond {s : Baire} {x : Tape} (h : ActualTuringLe (strategyTape s) x) :
    Can (bit x) s := C.readStrategy (s:=fun _ => s) (can_of_le h)

end IU823
