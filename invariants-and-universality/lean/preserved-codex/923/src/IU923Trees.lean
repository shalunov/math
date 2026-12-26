import IU923Code
import IU491Arithmetic

/-! From the primitive-recursive tests on paired prefix codes of §9.2.3
to the prefix-closed computable trees of the column lemma. -/

open InvariantsUniversality
open InvariantsUniversality.JP491EffectiveSeparation

namespace IU923

theorem PR.run_nat_primrec (t : PR) : Nat.Primrec (run t) := by
  induction t with
  | zero => exact .zero
  | succ => exact .succ
  | fst => exact .left
  | snd => exact .right
  | pair _ _ hf hg => exact hf.pair hg
  | comp _ _ hf hg => exact hf.comp hg
  | recn _ _ hf hg => exact hf.prec hg

namespace Trees

open Encodable (encode)

/-- The input word is translated from Booleans to the natural digits
used by `pre`. Include the empty prefix and the entire current prefix. -/
def tree (t : PR) : Test := fun p =>
  (List.range (p.1.length + 1)).all fun k =>
    decide (run t (Nat.pair (encode ((p.1.take k).map Bool.toNat)) (encode (p.2.take k))) = 0)

theorem tree_iff (t : PR) (u : List Bool) (v : List ℕ) :
    tree t (u, v) = true ↔ ∀ k ≤ u.length,
      run t (Nat.pair (encode ((u.take k).map Bool.toNat)) (encode (v.take k))) = 0 := by
  simp only [tree, List.all_eq_true, decide_eq_true_eq, List.mem_range, Nat.lt_succ_iff]

open Primrec in
theorem tree_primrec (t : PR) : Primrec (tree t) := by
  have hr : Primrec (run t) := Primrec.nat_iff.mpr t.run_nat_primrec
  have hb : Primrec (fun p : ℕ × (List Bool × List ℕ) =>
      (p.2.1.take p.1).map Bool.toNat) :=
    list_map (list_take.comp fst (fst.comp snd)) ((dom_bool Bool.toNat).comp snd).to₂
  have hn : Primrec (fun p : ℕ × (List Bool × List ℕ) => p.2.2.take p.1) :=
    list_take.comp fst (snd.comp snd)
  have he : PrimrecRel (fun (k : ℕ) (p : List Bool × List ℕ) =>
      run t (Nat.pair (encode ((p.1.take k).map Bool.toNat)) (encode (p.2.take k))) = 0) :=
    Primrec.eq.comp (hr.comp (Primrec₂.natPair.comp
      (Primrec.encode.comp hb) (Primrec.encode.comp hn))) (const 0)
  have h : PrimrecPred (fun p => tree t p = true) := by
    refine (he.forall_mem_list.comp (list_range.comp (succ.comp (list_length.comp fst)))
      Primrec.id).of_eq ?_
    intro p
    simp only [tree, List.all_eq_true, decide_eq_true_eq, id_eq]
  exact h.decide.of_eq fun _ => Bool.decide_eq_true

theorem tree_ok (t : PR) : TreeOK (tree t) := by
  intro u v _ hu k hk
  rw [tree_iff] at hu ⊢
  intro j hj
  have hjk : j ≤ k := le_trans hj (List.length_take_le _ _)
  rw [List.take_take, List.take_take, min_eq_left hjk]
  exact hu j (hjk.trans hk)

private theorem word_take {α : Type} (x : ℕ → α) {k n : ℕ} (hk : k ≤ n) :
    (word x n).take k = word x k := by
  unfold word
  rw [← List.map_take, List.take_range, min_eq_left hk]

private theorem word_pre (x : B) (n : ℕ) : encode (word x n) = pre x n := by
  unfold word pre
  apply congrArg encode
  refine List.ext_getElem (by simp) ?_
  intro i hi hi'
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]

theorem tree_word (t : PR) (x : JPCube.Cantor) (w : B) (n : ℕ) :
    tree t (word x n, word w n) = true ↔
      ∀ k ≤ n, run t (Nat.pair (pre (fun i => (x i).toNat) k) (pre w k)) = 0 := by
  rw [tree_iff, show (word x n).length = n by simp [word]]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have he : (word x k).map Bool.toNat = word (fun i => (x i).toNat) k := by
    unfold word
    rw [List.map_map]
    rfl
  rw [word_take x hk, word_take w hk, he, word_pre, word_pre]

theorem tree_projection (t : PR) (x : JPCube.Cantor) :
    x ∈ projSet (tree t) ↔ ∃ w : B, ∀ n,
      run t (Nat.pair (pre (fun i => (x i).toNat) n) (pre w n)) = 0 := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, fun n => (tree_word t x w n).mp (hw n) n le_rfl⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, fun n => (tree_word t x w n).mpr (fun k _ => hw k)⟩

end Trees

open Trees

theorem light.toJPCube {A : Set JPCube.Cantor}
    (h : light (fun x : JPCube.Cantor => fun n => (x n).toNat) (fun x => x ∈ A)) :
    JPCube.LightfaceDelta11 A := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := h
  refine ⟨tree p, tree q, (tree_primrec p).to_comp, (tree_primrec q).to_comp,
    tree_ok p, tree_ok q, ?_, ?_⟩
  · exact Set.ext fun x => (tree_projection p x).trans (hp x).symm
  · exact Set.ext fun x => (tree_projection q x).trans (hq x).symm

end IU923
