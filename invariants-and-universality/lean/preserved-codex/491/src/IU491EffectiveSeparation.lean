import Mathlib.Computability.Partrec
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Effective separation for two projections

The code is total on finite addresses. Only the interpretation needs a proof of
well-foundedness. A complete round chooses a bit and a positive witness entry,
then universally quantifies over the next negative witness entry.
-/

namespace InvariantsUniversality.JP491EffectiveSeparation

abbrev X := ℕ → Bool
abbrev Test := (List Bool × List ℕ) → Bool
abbrev Addr := List ℕ
abbrev State := ℕ × List Bool × List ℕ × List ℕ
abbrev Label := Option (Option (List Bool))
abbrev Code := Addr → Label

def word {α : Type} (x : ℕ → α) (n : ℕ) : List α :=
  (List.range n).map x

def TreeOK (T : Test) : Prop :=
  ∀ (u : List Bool) (v : List ℕ), u.length = v.length →
    T (u,v) = true → ∀ k ≤ u.length,
      T (u.take k,v.take k) = true

def projSet (T : Test) : Set X :=
  {x | ∃ y : ℕ → ℕ, ∀ n, T (word x n,word y n) = true}

def Child (c : Code) (b a : Addr) : Prop :=
  ∃ i : ℕ, b = a ++ [i] ∧
    (c a = none ∨ (c a = some none ∧ i = 0))

/-! ## Finite syntax -/

def sink : State := (4, [], [], [])

/-- Phases 0 through 3 implement union, complement, union, complement.
The sink also serves as the child of a failed positive test. -/
def step (P N : Test) (s : State) (i : ℕ) : State :=
  let u := s.2.1
  let v := s.2.2.1
  let w := s.2.2.2
  cond (decide (s.1 = 0))
    (cond (P (u,v)) (cond (N (u,w))
      (1, u ++ [Nat.bodd i], v ++ [Nat.div2 i], w) sink) sink)
    (cond (decide (s.1 = 1)) (cond (decide (i = 0)) (2, u, v, w) sink)
      (cond (decide (s.1 = 2)) (3, u, v, w ++ [i])
        (cond (decide (s.1 = 3)) (cond (decide (i = 0)) (0, u, v, w) sink) sink)))

def label (P N : Test) (s : State) : Label :=
  let u := s.2.1
  let v := s.2.2.1
  let w := s.2.2.2
  cond (decide (s.1 = 0))
    (cond (P (u,v)) (cond (N (u,w)) none (some (some u))) (some none))
    (cond (decide (s.1 = 1)) (some none)
      (cond (decide (s.1 = 2)) none
        (cond (decide (s.1 = 3)) (some none) (some (some [])))))

/-- The left fold runs exactly one transition per address entry. -/
def decodeAddr (P N : Test) (a : Addr) : State :=
  a.foldl (step P N) (0, [], [], [])

/-- A rejected positive test yields the complement of the universal cylinder.
Rejection only on the negative side yields the current input cylinder. -/
def separatorCode (P N : Test) : Code :=
  fun a => label P N (decodeAddr P N a)

/-! ## Computability of the decoder and the full label -/

section
open Computable

private theorem testNat {α : Type} [Primcodable α] {f : α → ℕ} (hf : Computable f)
    (n : ℕ) : Computable fun a => decide (f a = n) :=
  Primrec.eq.decide.to_comp.comp hf (const n)

private theorem step_computable (P N : Test) (cp : Computable P) (cn : Computable N) :
    Computable₂ (step P N) := by
  have ht : Computable (fun p : State × ℕ => p.1.1) := fst.comp fst
  have hu : Computable (fun p : State × ℕ => p.1.2.1) := fst.comp (snd.comp fst)
  have hv : Computable (fun p : State × ℕ => p.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have hw : Computable (fun p : State × ℕ => p.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  apply Computable₂.mk
  dsimp only [step]
  refine .cond (testNat ht 0)
    (.cond (cp.comp (hu.pair hv)) (.cond (cn.comp (hu.pair hw)) ?_ (.const _)) (.const _))
    (.cond (testNat ht 1) (.cond (testNat snd 0) ?_ (.const _))
      (.cond (testNat ht 2) ?_
        (.cond (testNat ht 3) (.cond (testNat snd 0) ?_ (.const _)) (.const _))))
  · exact (const _).pair ((list_concat.comp hu (nat_bodd.comp snd)).pair
      ((list_concat.comp hv (nat_div2.comp snd)).pair hw))
  · exact (const _).pair (hu.pair (hv.pair hw))
  · exact (const _).pair (hu.pair (hv.pair (list_concat.comp hw snd)))
  · exact (const _).pair (hu.pair (hv.pair hw))

private theorem label_computable (P N : Test) (cp : Computable P) (cn : Computable N) :
    Computable (label P N) := by
  have hu : Computable (fun s : State => s.2.1) := fst.comp snd
  have hv : Computable (fun s : State => s.2.2.1) := fst.comp (snd.comp snd)
  have hw : Computable (fun s : State => s.2.2.2) := snd.comp (snd.comp snd)
  unfold label
  exact .cond (testNat fst 0)
    (.cond (cp.comp (hu.pair hv))
      (.cond (cn.comp (hu.pair hw)) (.const _) (option_some.comp (option_some.comp hu)))
      (.const _))
    (.cond (testNat fst 1) (.const _)
      (.cond (testNat fst 2) (.const _) (.cond (testNat fst 3) (.const _) (.const _))))

end

open Computable in
private theorem foldAddr_computable {f : State → ℕ → State} (hf : Computable₂ f) (s : State) :
    Computable (fun a : Addr => a.foldl f s) := by
  let next (a : Addr) (p : ℕ × State) := f p.2 ((a[p.1]?).getD 0)
  have hc : Computable₂ next :=
    (hf.comp (snd.comp snd)
      ((list_getElem?.comp fst (fst.comp snd)).option_getD (const 0))).to₂
  refine (nat_rec list_length (const s) hc).of_eq ?_
  intro a
  suffices ∀ n ≤ a.length, Nat.rec (motive := fun _ => State) s
      (fun i r => next a (i, r)) n = (a.take n).foldl f s by
    simpa using this a.length le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append]
    simp [next, ih (Nat.le_of_succ_le hn), List.getElem?_eq_getElem hn]

theorem decodeAddr_computable (P N : Test)
    (cp : Computable P) (cn : Computable N) :
    Computable (decodeAddr P N) :=
  foldAddr_computable (step_computable P N cp cn) (0, [], [], [])

theorem separatorCode_computable (P N : Test)
    (cp : Computable P) (cn : Computable N) :
    Computable (separatorCode P N) :=
  (label_computable P N cp cn).comp (decodeAddr_computable P N cp cn)

/-! ## Interpretation of arbitrary well-founded codes -/

def cyl (u : List Bool) : Set X :=
  PiNat.cylinder (E := fun _ => Bool) (fun i => (u[i]?).getD false) u.length

noncomputable def denote (c : Code) (h : WellFounded (Child c)) : Addr → Set X :=
  h.fix (C := fun _ => Set X) fun a rec =>
    match ha : c a with
    | none => ⋃ i : ℕ, rec (a ++ [i]) ⟨i, rfl, Or.inl ha⟩
    | some none => (rec (a ++ [0]) ⟨0, rfl, Or.inr ⟨ha, rfl⟩⟩)ᶜ
    | some (some u) => cyl u

theorem denote_union (c : Code) (h : WellFounded (Child c)) (a : Addr) (ha : c a = none) :
    denote c h a = ⋃ i : ℕ, denote c h (a ++ [i]) := by
  unfold denote
  rw [WellFounded.fix_eq]
  split <;> rename_i he <;> rw [ha] at he <;> cases he

theorem denote_compl (c : Code) (h : WellFounded (Child c)) (a : Addr) (ha : c a = some none) :
    denote c h a = (denote c h (a ++ [0]))ᶜ := by
  unfold denote
  rw [WellFounded.fix_eq]
  split <;> rename_i he <;> rw [ha] at he <;> cases he

theorem denote_cylinder (c : Code) (h : WellFounded (Child c)) (a : Addr) (u : List Bool)
    (ha : c a = some (some u)) :
    denote c h a = PiNat.cylinder (E := fun _ => Bool)
      (fun i => (u[i]?).getD false) u.length := by
  unfold denote
  rw [WellFounded.fix_eq]
  split <;> rename_i he <;> rw [ha] at he <;> cases he
  rfl

/-! ## The four edges of one round -/

private theorem decode_snoc (P N : Test) (a : Addr) (i : ℕ) :
    decodeAddr P N (a ++ [i]) = step P N (decodeAddr P N a) i := by
  simp [decodeAddr, List.foldl_append]

private def descend (a : Addr) (k q : ℕ) : Addr :=
  a ++ [k] ++ [0] ++ [q] ++ [0]

section
variable {P N : Test} {a : Addr} {u : List Bool} {v w : List ℕ}

private theorem reject_pos (ha : decodeAddr P N a = (0, u, v, w))
    (h : P (u,v) = false) :
    separatorCode P N a = some none ∧ separatorCode P N (a ++ [0]) = some (some []) := by
  simp [separatorCode, decode_snoc, ha, label, step, h, sink]

private theorem reject_neg (ha : decodeAddr P N a = (0, u, v, w))
    (h : P (u,v) = true) (g : N (u,w) = false) :
    separatorCode P N a = some (some u) := by
  simp [separatorCode, ha, label, h, g]

private theorem live (ha : decodeAddr P N a = (0, u, v, w))
    (h : P (u,v) = true) (g : N (u,w) = true) :
    separatorCode P N a = none ∧
    (∀ k, separatorCode P N (a ++ [k]) = some none) ∧
    (∀ k, separatorCode P N (a ++ [k] ++ [0]) = none) ∧
    (∀ k q, separatorCode P N (a ++ [k] ++ [0] ++ [q]) = some none) ∧
    ∀ k q, decodeAddr P N (descend a k q) =
      (0, u ++ [Nat.bodd k], v ++ [Nat.div2 k], w ++ [q]) := by
  simp only [separatorCode, descend, decode_snoc, ha]
  simp [step, label, h, g]

end

/-! ## Ruling out an infinite sequence of live rounds -/

/-- Read the diagonal of an increasing sequence of words, even if it starts above the root. -/
private theorem realize_words {α : Type} (s : ℕ → List α)
    (h : ∀ n, ∃ a, s (n + 1) = s n ++ [a]) :
    ∃ x : ℕ → α, ∀ n, n ≤ (s n).length ∧ word x n = (s n).take n := by
  have len (n : ℕ) : n ≤ (s n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨a, ha⟩ := h n
      simpa [ha] using ih
  have pref (m n : ℕ) (hmn : m ≤ n) : List.IsPrefix (s m) (s n) := by
    induction n, hmn using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ n _ ih =>
      obtain ⟨a, ha⟩ := h n
      exact ih.trans ⟨[a], ha.symm⟩
  refine ⟨fun i => (s (i + 1))[i]'(len (i + 1)), fun n => ⟨len n, ?_⟩⟩
  apply List.ext_getElem
  · simp [word, Nat.min_eq_left (len n)]
  · intro i hi hi'
    have hin : i < n := by simpa [word] using hi
    simp only [word, List.getElem_map, List.getElem_range, List.getElem_take]
    exact (pref (i + 1) n hin).getElem (len (i + 1))

private theorem no_branch (P N : Test) (hp : TreeOK P) (hn : TreeOK N)
    (hd : Disjoint (projSet P) (projSet N)) (D : ℕ → List Bool × List ℕ × List ℕ)
    (pos : ∀ n, P ((D n).1, (D n).2.1) = true)
    (neg : ∀ n, N ((D n).1, (D n).2.2) = true)
    (sync : ∀ n, (D n).1.length = (D n).2.1.length ∧ (D n).1.length = (D n).2.2.length)
    (next : ∀ n, ∃ (b : Bool) (p q : ℕ),
      D (n + 1) = ((D n).1 ++ [b], (D n).2.1 ++ [p], (D n).2.2 ++ [q])) : False := by
  obtain ⟨x, hx⟩ := realize_words (fun n => (D n).1) fun n => by
    obtain ⟨b, p, q, e⟩ := next n
    exact ⟨b, congrArg Prod.fst e⟩
  obtain ⟨y, hy⟩ := realize_words (fun n => (D n).2.1) fun n => by
    obtain ⟨b, p, q, e⟩ := next n
    exact ⟨p, congrArg (fun d => d.2.1) e⟩
  obtain ⟨z, hz⟩ := realize_words (fun n => (D n).2.2) fun n => by
    obtain ⟨b, p, q, e⟩ := next n
    exact ⟨q, congrArg (fun d => d.2.2) e⟩
  refine hd.notMem_of_mem_left (a := x) ⟨y, fun n => ?_⟩ ⟨z, fun n => ?_⟩
  · rw [(hx n).2, (hy n).2]
    exact hp _ _ (sync n).1 (pos n) n (hx n).1
  · rw [(hx n).2, (hz n).2]
    exact hn _ _ (sync n).2 (neg n) n (hx n).1

private abbrev Prefixes := List Bool × List ℕ × List ℕ

private def Round (P N : Test) (e d : Prefixes) : Prop :=
  P (d.1, d.2.1) = true ∧ N (d.1, d.2.2) = true ∧
    (d.1.length = d.2.1.length ∧ d.1.length = d.2.2.length) ∧
    ∃ (b : Bool) (p q : ℕ), e = (d.1 ++ [b], d.2.1 ++ [p], d.2.2 ++ [q])

private theorem round_wf (P N : Test) (hp : TreeOK P) (hn : TreeOK N)
    (hd : Disjoint (projSet P) (projSet N)) : WellFounded (Round P N) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  refine ⟨fun ⟨D, h⟩ => ?_⟩
  exact no_branch P N hp hn hd D (fun n => (h n).1) (fun n => (h n).2.1)
    (fun n => (h n).2.2.1) (fun n => (h n).2.2.2)

/-! ## Accessibility of the expanded code -/

/-- The positive witness advances with the bit. The negative witness catches
up at phase 3. This holds even on addresses outside the syntax tree. -/
private def balanced (s : State) : Prop :=
  s.2.2.1.length = s.2.1.length ∧
    s.2.1.length = s.2.2.2.length + (if s.1 = 1 ∨ s.1 = 2 then 1 else 0)

private theorem synchronized {P N : Test} {u : List Bool} {v w : List ℕ} {a : Addr}
    (ha : decodeAddr P N a = (0, u, v, w)) : u.length = v.length ∧ u.length = w.length := by
  suffices ∀ b, balanced (decodeAddr P N b) by
    have h := this a
    rw [ha] at h
    exact ⟨h.1.symm, h.2⟩
  intro b
  induction b using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton b i ih =>
    rw [decode_snoc]
    generalize decodeAddr P N b = s at ih ⊢
    rcases s with ⟨t, u, v, w⟩
    rcases t with _ | _ | _ | _ | t
    · cases h : P (u,v) <;> cases g : N (u,w) <;> simp_all [balanced, step, sink]
    · cases i <;> simp_all [balanced, step, sink]
    · simp_all [balanced, step]
    · cases i <;> simp_all [balanced, step, sink]
    · simp [balanced, step, sink]

section
variable {c : Code} {a : Addr}

private theorem acc_leaf {u : List Bool} (ha : c a = some (some u)) : Acc (Child c) a := by
  constructor
  simp [Child, ha]

private theorem acc_compl (ha : c a = some none) (h : Acc (Child c) (a ++ [0])) :
    Acc (Child c) a := by
  constructor
  simpa [Child, ha] using h

private theorem acc_union (ha : c a = none) (h : ∀ i, Acc (Child c) (a ++ [i])) :
    Acc (Child c) a := by
  constructor
  simp only [Child, ha, true_or, and_true]
  rintro _ ⟨i, rfl⟩
  exact h i

end

private theorem acc_root (P N : Test) (hp : TreeOK P) (hn : TreeOK N)
    (hd : Disjoint (projSet P) (projSet N)) : Acc (Child (separatorCode P N)) [] := by
  suffices ∀ (d : Prefixes) (a : Addr), decodeAddr P N a = (0, d) →
      Acc (Child (separatorCode P N)) a from this ([], [], []) [] rfl
  intro d
  induction d using (round_wf P N hp hn hd).induction with
  | h d ih =>
    rcases d with ⟨u, v, w⟩
    intro a ha
    obtain ⟨lv, lw⟩ := synchronized ha
    cases hv : P (u,v) with
    | false =>
      obtain ⟨h, g⟩ := reject_pos ha hv
      exact acc_compl h (acc_leaf g)
    | true =>
      cases hw : N (u,w) with
      | false => exact acc_leaf (reject_neg ha hv hw)
      | true =>
        obtain ⟨h₀, h₁, h₂, h₃, he⟩ := live ha hv hw
        refine acc_union h₀ fun k => acc_compl (h₁ k) <|
          acc_union (h₂ k) fun q => acc_compl (h₃ k q) ?_
        exact ih (_, _, _) ⟨hv, hw, ⟨lv, lw⟩, k.bodd, k.div2, q, rfl⟩ _ (he k q)

private theorem edge_or_sink (P N : Test) (a : Addr) (i : ℕ) :
    Child (separatorCode P N) (a ++ [i]) a ∨ decodeAddr P N (a ++ [i]) = sink := by
  rw [decode_snoc]
  unfold Child separatorCode
  generalize decodeAddr P N a = s
  rcases s with ⟨t, u, v, w⟩
  rcases t with _ | _ | _ | _ | t
  · cases h : P (u,v) <;> cases g : N (u,w) <;> simp [step, label, h, g]
  · cases i <;> simp [step, label]
  · simp [label]
  · cases i <;> simp [step, label]
  · simp [step]

theorem separator_wf (P N : Test)
    (hp : TreeOK P) (hn : TreeOK N)
    (hd : Disjoint (projSet P) (projSet N)) :
    WellFounded (Child (separatorCode P N)) := by
  constructor
  intro a
  induction a using List.reverseRecOn with
  | nil => exact acc_root P N hp hn hd
  | append_singleton a i ih =>
    rcases edge_or_sink P N a i with h | h
    · exact ih.inv h
    · apply acc_leaf (u := [])
      rw [separatorCode, h]
      rfl

/-! ## Local semantics with prescribed prefixes -/

private theorem cyl_iff (x : X) (u : List Bool) :
    x ∈ cyl u ↔ word x u.length = u := by
  rw [cyl, PiNat.mem_cylinder_iff]
  constructor
  · intro h
    apply List.ext_getElem
    · simp [word]
    · intro i hi hu
      simpa [word, List.getElem?_eq_getElem hu] using h i hu
  · intro h i hi
    have hx := congrArg (fun t => t[i]?) h
    have hi' : i < (word x u.length).length := by simpa [word] using hi
    rw [← hx, List.getElem?_eq_getElem hi']
    simp [word]

private theorem word_snoc {α : Type} (x : ℕ → α) (u : List α) (b : α) :
    word x (u ++ [b]).length = u ++ [b] ↔ word x u.length = u ∧ x u.length = b := by
  have e : word x (u ++ [b]).length = word x u.length ++ [x u.length] := by
    simp [word, List.range_succ]
  rw [e]
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp [word])
    exact ⟨h₁, (List.cons.inj h₂).1⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]

/-- Both the input and the existential witness must extend the stored words. -/
def through (T : Test) (u : List Bool) (v : List ℕ) (x : X) : Prop :=
  x ∈ cyl u ∧ ∃ y : ℕ → ℕ, word y v.length = v ∧ ∀ n, T (word x n, word y n) = true

private theorem through_accept {T : Test} {u : List Bool} {v : List ℕ} {x : X}
    (h : through T u v x) (len : u.length = v.length) : T (u,v) = true := by
  obtain ⟨hu, y, hv, hy⟩ := h
  have e := hy u.length
  rwa [(cyl_iff x u).mp hu, len, hv] at e

private theorem through_extend {T : Test} {u : List Bool} {v : List ℕ} {x : X}
    (h : through T u v x) : ∃ p, through T (u ++ [x u.length]) (v ++ [p]) x := by
  obtain ⟨hu, y, hv, hy⟩ := h
  exact ⟨y v.length, (cyl_iff _ _).mpr ((word_snoc _ _ _).mpr ⟨(cyl_iff _ _).mp hu, rfl⟩),
    y, (word_snoc _ _ _).mpr ⟨hv, rfl⟩, hy⟩

private theorem mem_live {P N : Test} (h : WellFounded (Child (separatorCode P N)))
    {a : Addr} {u : List Bool} {v w : List ℕ} (ha : decodeAddr P N a = (0, u, v, w))
    (hv : P (u,v) = true) (hw : N (u,w) = true) (x : X) :
    x ∈ denote (separatorCode P N) h a ↔
      ∃ k, ∀ q, x ∈ denote (separatorCode P N) h (descend a k q) := by
  obtain ⟨h₀, h₁, h₂, h₃, _⟩ := live ha hv hw
  rw [denote_union _ h a h₀]
  simp only [Set.mem_iUnion, fun k => denote_compl _ h _ (h₁ k),
    fun k => denote_union _ h _ (h₂ k), fun k q => denote_compl _ h _ (h₃ k q),
    Set.mem_compl_iff, not_exists, not_not, descend]

/-- Every synchronized address denotes a subset of its input cylinder.
Within that cylinder the two local projections are separated. -/
theorem local_spec (P N : Test) (hp : TreeOK P) (hn : TreeOK N)
    (hd : Disjoint (projSet P) (projSet N))
    (u : List Bool) (v w : List ℕ) (a : Addr) (ha : decodeAddr P N a = (0, u, v, w)) :
    let S := denote (separatorCode P N) (separator_wf P N hp hn hd) a
    S ⊆ cyl u ∧ (∀ x, through P u v x → x ∈ S) ∧ (∀ x, through N u w x → x ∉ S) := by
  let h := separator_wf P N hp hn hd
  let S := denote (separatorCode P N) h
  suffices ∀ (d : Prefixes) (b : Addr), decodeAddr P N b = (0, d) →
      S b ⊆ cyl d.1 ∧ (∀ x, through P d.1 d.2.1 x → x ∈ S b) ∧
      (∀ x, through N d.1 d.2.2 x → x ∉ S b) from this (u, v, w) a ha
  clear ha a u v w
  intro d
  induction d using (round_wf P N hp hn hd).induction with
  | h d ih =>
    rcases d with ⟨u, v, w⟩
    intro a ha
    obtain ⟨lv, lw⟩ := synchronized ha
    dsimp only
    cases hv : P (u,v) with
    | false =>
      obtain ⟨e, f⟩ := reject_pos ha hv
      have empty : S a = ∅ := by
        unfold S
        rw [denote_compl _ h _ e, denote_cylinder _ h _ [] f]
        simp
      rw [empty]
      refine ⟨Set.empty_subset _, fun x hx => ?_, fun _ _ => Set.notMem_empty _⟩
      exact Bool.false_ne_true (hv.symm.trans (through_accept hx lv)) |>.elim
    | true =>
      cases hw : N (u,w) with
      | false =>
        have eq : S a = cyl u := denote_cylinder _ h _ u (reject_neg ha hv hw)
        rw [eq]
        refine ⟨Set.Subset.rfl, fun _ hx => hx.1, fun _ hx => ?_⟩
        exact Bool.false_ne_true (hw.symm.trans (through_accept hx lw)) |>.elim
      | true =>
        obtain ⟨_, _, _, _, he⟩ := live ha hv hw
        have sub (k q : ℕ) := ih (_, _, _) ⟨hv, hw, ⟨lv, lw⟩, k.bodd, k.div2, q, rfl⟩ _ (he k q)
        -- Taking just q = 0 forces the chosen bit, even for the negative projection.
        have bit_eq (x : X) (k : ℕ) (hk : ∀ q, x ∈ S (descend a k q)) :
            word x u.length = u ∧ x u.length = k.bodd :=
          (word_snoc _ _ _).mp ((cyl_iff _ _).mp ((sub k 0).1 (hk 0)))
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          obtain ⟨k, hk⟩ := (mem_live h ha hv hw x).mp hx
          exact (cyl_iff _ _).mpr (bit_eq x k hk).1
        · intro x hx
          obtain ⟨p, hx'⟩ := through_extend hx
          refine (mem_live h ha hv hw x).mpr ⟨Nat.bit (x u.length) p, fun q => ?_⟩
          apply (sub _ q).2.1 x
          simpa only [Nat.bodd_bit, Nat.div2_bit] using hx'
        · intro x hx hmem
          obtain ⟨q, hx'⟩ := through_extend hx
          obtain ⟨k, hk⟩ := (mem_live h ha hv hw x).mp hmem
          rw [(bit_eq x k hk).2] at hx'
          exact (sub k q).2.2 x hx' (hk q)

theorem separator_spec (P N : Test)
    (hp : TreeOK P) (hn : TreeOK N)
    (hd : Disjoint (projSet P) (projSet N)) :
    let S := denote (separatorCode P N)
      (separator_wf P N hp hn hd) []
    projSet P ⊆ S ∧ Disjoint S (projSet N) := by
  obtain ⟨_, pos, neg⟩ := local_spec P N hp hn hd [] [] [] [] rfl
  have root (T : Test) (x : X) : x ∈ projSet T → through T [] [] x := by
    rintro ⟨y, hy⟩
    exact ⟨(cyl_iff _ _).mpr rfl, y, rfl, hy⟩
  exact ⟨fun x hx => pos x (root P x hx),
    Set.disjoint_left.mpr fun x hx hn' => neg x (root N x hn') hx⟩

theorem complementary_code (P N : Test)
    (cp : Computable P) (cn : Computable N)
    (hp : TreeOK P) (hn : TreeOK N)
    (he : projSet N = (projSet P)ᶜ) :
    Computable (separatorCode P N) ∧
    ∃ h : WellFounded (Child (separatorCode P N)),
      denote (separatorCode P N) h [] = projSet P := by
  have hd : Disjoint (projSet P) (projSet N) := by
    rw [he]
    exact disjoint_compl_right
  obtain ⟨hsub, hdis⟩ := separator_spec P N hp hn hd
  refine ⟨separatorCode_computable P N cp cn, separator_wf P N hp hn hd, Set.Subset.antisymm ?_ hsub⟩
  rw [he] at hdis
  exact fun _ hx => Set.notMem_compl_iff.mp (hdis.notMem_of_mem_left hx)

end InvariantsUniversality.JP491EffectiveSeparation
