import IU823Game
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}

variable {a b c d u v : Fn M}

theorem fnVal (M : Model.{u}) (z : M.obj) : Inside (val M z) := graph_exists (by fd)
theorem Inside.word (h : Inside a) (k : Inside b) : Inside (IU823FO.word a b) :=
  graph_exists (Num.word (FnV.fixed h) (FnV.fixed k) (by fd))
theorem Inside.stream (h : Inside a) (k : Inside b) : Inside (IU823FO.stream a b) :=
  (FnV.stream (A:=base M) (FnV.fixed h) (FnV.fixed k)).internal M.empty
theorem Inside.response (h : Inside a) : Inside (IU823FO.response a) :=
  (FnV.response (A:=base M) (FnV.fixed h)).internal M.empty

theorem Inside.wh (h : Inside a) (k : Inside b) :
    Step (fun i w => put (put w (a i)) (lo (b i))) :=
  fun i w => (w.put ((FnV.fixed h).call i)).put ((FnV.fixed k).call i).lo
theorem Inside.hh (h : Inside a) (k : Inside b) :
    Step (fun i w => cp w (cp (a i) (b i))) :=
  fun i w => w.cp (((FnV.fixed h).call i).cp ((FnV.fixed k).call i))
theorem hist_zero (h : Inside a) (k : Inside b) : history a b 0 = 0 := iter_zero _ (h.hh k)
theorem hist_s (h : Inside a) (k : Inside b) (i : N M) :
    history a b (S i) = cp (history a b i) (cp (a i) (b i)) := iter_succ _ (h.hh k) _
theorem word_zero (h : Inside a) (k : Inside b) : word a b 0 = 0 := iter_zero _ (h.wh k)
theorem word_s (h : Inside a) (k : Inside b) (i : N M) :
    word a b (S i) = put (put (word a b i) (a i)) (lo (b i)) := iter_succ _ (h.wh k) _

syntax "fo7" : tactic
macro_rules
  | `(tactic| fo7) => `(tactic| first
    | with_reducible apply D.pre | with_reducible apply Num.word
    | with_reducible apply Num.history | fo6)
macro "fpure" : tactic => `(tactic| repeat' fo7)

theorem history_exact (h : Inside a) (k : Inside b) (l : Inside c) (r : Inside d)
    (n : N M) :
    history a b n = history c d n ↔ ∀ i, i < n → a i = c i ∧ b i = d i := by
  apply D.ind (r:=fun n => history a b n = history c d n ↔
    ∀ i, i < n → a i = c i ∧ b i = d i) _ _ _ n
  · obtain ⟨_,rfl⟩ := h.repr
    obtain ⟨_,rfl⟩ := k.repr
    obtain ⟨_,rfl⟩ := l.repr
    obtain ⟨_,rfl⟩ := r.repr
    fpure
  · exact iff_of_true ((hist_zero h k).trans (hist_zero l r).symm)
      (fun i hi => (lt0 _ hi).elim)
  intro j ih
  rw [hist_s h k,hist_s l r]
  constructor
  · intro e i hi
    obtain ⟨p,q⟩ := cp_inj e
    rcases ltS.mp hi with rfl|t
    · exact cp_inj q
    · exact ih.mp p i t
  · intro e
    rw [ih.mpr (fun i u => e i (trans u (next _))),(e _ (next j)).1,(e _ (next j)).2]

theorem hist_calc (h : Inside a) (k : Inside b) (l : Inside c) (e0 : c 0 = 0)
    (es : ∀ i, c (S i) = cp (c i) (cp (a i) (b i))) (n : N M) :
    history a b n = c n := by
  apply D.ind (r:=fun i => history a b i = c i) _ ((hist_zero h k).trans e0.symm) _ n
  · obtain ⟨_,rfl⟩ := h.repr
    obtain ⟨_,rfl⟩ := k.repr
    obtain ⟨_,rfl⟩ := l.repr
    fpure
  · intro i ih; rw [hist_s h k,es,ih]
theorem word_calc (h : Inside a) (k : Inside b) (l : Inside c) (e0 : c 0 = 0)
    (es : ∀ i, c (S i) = put (put (c i) (a i)) (lo (b i))) (n : N M) :
    word a b n = c n := by
  apply D.ind (r:=fun i => word a b i = c i) _ ((word_zero h k).trans e0.symm) _ n
  · obtain ⟨_,rfl⟩ := h.repr
    obtain ⟨_,rfl⟩ := k.repr
    obtain ⟨_,rfl⟩ := l.repr
    fpure
  · intro i ih; rw [word_s h k,es,ih]

structure Chain (u : Fn M) : Prop where
  internal : Inside u
  more : ∀ n, lo (u n) < lo (u (S n))
  pre : ∀ n, Pre (u n) (u (S n))

theorem Chain.size (h : Chain u) (n : N M) : n ≤ lo (u n) := by
  apply D.ind (r:=fun n => n ≤ lo (u n)) _ (zle _) _ n
  · obtain ⟨_,rfl⟩ := h.internal.repr; fd
  · intro i ih; exact Sle.mpr (llt ih (h.more _))

theorem Chain.mono (h : Chain u) {i j : N M} (e : i ≤ j) : Pre (u i) (u j) := by
  apply D.ind (r:=fun k => i ≤ k → Pre (u i) (u k)) _ _ _ j e
  · obtain ⟨_,rfl⟩ := h.internal.repr; fpure
  · intro a; rw [anti a (zle _)]; exact Pre.refl _
  · intro k ih a
    rcases a with a|a
    · rw [a]; exact Pre.refl _
    exact (ih (ltS.mp a)).trans (h.pre _)

def lim (u : Fn M) (i : N M) := look (u (S i)) i
theorem Chain.readout (h : Chain u) {n i : N M} (e : i < lo (u n)) :
    lim u i = look (u n) i := by
  rcases total (S i) n with t|t
  · exact (h.mono t).2 i (tll (next i) (h.size _))
  · exact ((h.mono (.inr t)).2 i e).symm

theorem words (h : Inside a) (k : Inside b) : Chain (word a b) := by
  refine ⟨h.word k,fun i => ?_,fun i => ?_⟩ <;> rw [word_s h k]
  · exact trans (grow _ _) (grow _ _)
  · exact (prePut _ _).trans (prePut _ _)

theorem read_bit (h : Inside a) (k : Inside b) {n i : N M} (e : i < lo (word a b n)) :
    bit (input a b) i = bool (look (word a b n) i) :=
  ((h.stream k).bit_tape _).trans (congrArg bool ((words h k).readout e))
end IU823FO
