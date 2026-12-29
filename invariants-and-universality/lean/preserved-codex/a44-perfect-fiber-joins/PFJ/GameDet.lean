import LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.BorelDeterminacy

/-!
# Countable Borel games with paired histories

Adapted from the Invariants and Universality Manthe history and payoff
adapters. A play interleaves arbitrary moves of the same type. Strategies
are exposed as total functions on lists of completed rounds, with the
current first move also available to player II.
-/

open Set Function MeasureTheory
open Descriptive Tree GaleStewartGame
open scoped Stream'.Discrete

namespace PFJ
namespace GameDet

private def full (M : Type) : Descriptive.tree M :=
  ⟨Set.univ, by intro x a h; exact Set.mem_univ x⟩

variable {M : Type}

private def node (r : List M) : full M := ⟨r, Set.mem_univ _⟩

private theorem pruned [Nonempty M] : Tree.IsPruned (full M) :=
  fun _ => ⟨⟨Classical.choice (inferInstance : Nonempty M), Set.mem_univ _⟩⟩

private def pairPlay (z : Stream' M) : (ℕ → M) × (ℕ → M) :=
  (fun n => z.get (2*n), fun n => z.get (2*n+1))

private def weave (x y : ℕ → M) : Stream' M :=
  fun k => if k % 2 = 0 then x (k/2) else y (k/2)

private theorem even_move (x y : ℕ → M) (n : ℕ) : (weave x y).get (2*n) = x n := by
  have hm : (2*n)%2 = 0 := by omega
  have hd : (2*n)/2 = n := by omega
  simp only [weave, Stream'.get, hm, ite_true, hd]

private theorem odd_move (x y : ℕ → M) (n : ℕ) : (weave x y).get (2*n+1) = y n := by
  have hm : (2*n+1)%2 ≠ 0 := by omega
  have hd : (2*n+1)/2 = n := by omega
  simp only [weave, Stream'.get, ite_eq_right hm, hd]

private theorem pair_weave (x y : ℕ → M) : pairPlay (weave x y) = (x,y) :=
  Prod.ext (funext (even_move x y)) (funext (odd_move x y))

private def flatten (r : List (M × M)) : List M := r.flatMap fun p => [p.1, p.2]

private theorem take_even (x y : ℕ → M) (n : ℕ) :
    (weave x y).take (2*n) = flatten (List.ofFn fun i : Fin n => (x i, y i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : 2*(n+1) = 2*n+1+1 := by omega
    rw [hn, Stream'.take_succ', Stream'.take_succ', ih, even_move, odd_move,
      List.ofFn_succ_last (f := fun i : Fin (n+1) => (x i, y i))]
    simp only [flatten, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, List.cons_append, List.nil_append, Fin.val_castSucc, Fin.val_last]

private theorem take_odd (x y : ℕ → M) (n : ℕ) :
    (weave x y).take (2*n+1) = flatten (List.ofFn fun i : Fin n => (x i, y i)) ++ [x n] := by
  rw [Stream'.take_succ', take_even, even_move]

private def game (W : Set ((ℕ → M) × (ℕ → M))) : GaleStewartGame.Game M where
  tree := full M
  payoff := (pairPlay ∘ Subtype.val) ⁻¹' W

private theorem gameBorel [MeasurableSpace M] {W : Set ((ℕ → M) × (ℕ → M))} (hW : MeasurableSet W) :
    MeasurableSet[borel _] (game W).payoff := by
  let _ : TopologicalSpace M := ⊥
  let _ : DiscreteTopology M := ⟨rfl⟩
  let _ : MeasurableSpace (Tree.body (full M)) := borel _
  let _ : BorelSpace (Tree.body (full M)) := ⟨rfl⟩
  have read (i : ℕ) : Measurable (fun z : Tree.body (full M) => z.val.get i) := by
    have h : Continuous (fun z : Stream' M => z.get i) := continuous_apply i
    intro s _
    exact ((isOpen_discrete s).preimage (h.comp continuous_subtype_val)).measurableSet
  have hm : Measurable (fun z : Tree.body (full M) => pairPlay z.val) :=
    (Measurable.of_eval (fun i => read (2*i))).prodMk (Measurable.of_eval fun i => read (2*i+1))
  exact hm hW

open scoped Classical in
private noncomputable def table [Nonempty M] {p : Player} (S : Strategy (full M) p)
    (r : List M) : M :=
  if h : IsPosition r p then (S (node r) h).val else Classical.choice (inferInstance : Nonempty M)

/-- Agreement with the table on a player's turns ensures that the play
lies in the body of that player's strategy tree. -/
private theorem compatible [Nonempty M] {p : Player} (S : Strategy (full M) p)
    (z : Stream' M) (hz : ∀ k, IsPosition (z.take k) p → z.get k = table S (z.take k)) :
    z ∈ Tree.body S.pre.subtree := by
  intro v hv
  refine ⟨Set.mem_univ v, ?_⟩
  intro y a hPrefix hPos
  have hPr := Stream'.Discrete.principalOpen_mono hPrefix hv
  obtain ⟨hy, hA⟩ := Stream'.Discrete.principalOpen_concat.mp hPr
  have hY : y = z.take y.length :=
    (Stream'.Discrete.principalOpen_iff_restrict _ _).mp hy
  have hP : IsPosition (z.take y.length) p := by rwa [← hY]
  have hOwn := hz y.length hP
  rw [← hY, table, dite_eq_left hPos] at hOwn
  apply Set.mem_singleton_iff.mpr
  apply Tree.ExtensionsAt.ext
  exact hA.symm.trans hOwn

end GameDet

open GameDet

/-- Borel determinacy with countable moves. Player I sees the completed pairs.
Player II sees those pairs and the current move of player I. -/
theorem gameDet (M : Type) [Countable M] [Nonempty M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (W : Set ((ℕ → M) × (ℕ → M))) (hW : MeasurableSet W) :
    (∃ σ : List (M × M) → M, ∀ x y : ℕ → M,
      (∀ n, x n = σ (List.ofFn fun i : Fin n => (x i, y i))) → (x,y) ∈ W) ∨
    (∃ τ : List (M × M) → M → M, ∀ x y : ℕ → M,
      (∀ n, y n = τ (List.ofFn fun i : Fin n => (x i, y i)) (x n)) → (x,y) ∉ W) := by
  have hd : (game W).IsDetermined :=
    GaleStewartGame.borel_determinacy (GameDet.gameBorel hW) pruned
  obtain ⟨p, S, hS⟩ := hd
  cases p with
  | zero =>
    refine Or.inl ⟨fun r => table S (flatten r), ?_⟩
    intro x y h
    have hc : weave x y ∈ Tree.body S.pre.subtree := by
      apply compatible S
      intro k hk
      have hp : k % 2 = 0 := by simpa only [IsPosition, Stream'.length_take, Player.zero_toNat] using hk
      have he : k = 2*(k/2) := by omega
      rw [he, even_move, take_even]
      exact h (k/2)
    obtain ⟨play, hp, he⟩ := hS hc
    change pairPlay play.val ∈ W at hp
    rwa [he, pair_weave] at hp
  | one =>
    refine Or.inr ⟨fun r a => table S (flatten r ++ [a]), ?_⟩
    intro x y h
    have hc : weave x y ∈ Tree.body S.pre.subtree := by
      apply compatible S
      intro k hk
      have hp : k % 2 = 1 := by simpa only [IsPosition, Stream'.length_take, Player.one_toNat] using hk
      have he : k = 2*(k/2)+1 := by omega
      rw [he, odd_move, take_odd]
      exact h (k/2)
    obtain ⟨play, hp, he⟩ := hS hc
    change pairPlay play.val ∉ W at hp
    rwa [he, pair_weave] at hp

end PFJ
