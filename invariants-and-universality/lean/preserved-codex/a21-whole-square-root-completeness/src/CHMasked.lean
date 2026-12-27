import CHInduction

/-! Exclude specified positions from a matching, with an explicit price
in the original lengths. Dummy marks have disjoint values. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
open Finset
open scoped Classical

variable {α : Type} {s N c m : ℕ} {u v : List α}

def mark (u : List α) (S : Finset (Fin u.length)) (b : Bool) :=
  List.ofFn fun i => (u.get i, if i ∈ S then some b else none)

theorem mark_len (u : List α) (S : Finset (Fin u.length)) (b : Bool) :
    (mark u S b).length = u.length := List.length_ofFn

theorem mark_read (u : List α) (S : Finset (Fin u.length)) (b : Bool)
    (i : Fin (mark u S b).length) :
    (mark u S b).get i = (u.get (i.cast (mark_len u S b)),
      if i.cast (mark_len u S b) ∈ S then some b else none) :=
  List.get_ofFn _ _

theorem reg_mark (S : Finset (Fin u.length)) (b : Bool) {r : ℕ → Fin N} {o : ℕ}
    {f : α → ℕ} (hu : regular s c r o u f) :
    regular s c r o (mark u S b) (fun z => f z.1) := by
  intro i j h
  rw [mark_read,mark_read]
  exact hu (i.cast (mark_len u S b)) (j.cast (mark_len u S b)) h

theorem mark_match (S : Finset (Fin u.length)) (T : Finset (Fin v.length))
    (M : Match u v m) : m ≤ best (mark u S false) (mark v T true) + S.card + T.card := by
  let A := univ.filter fun i => M.left i ∈ S
  let B := univ.filter fun i => M.right i ∈ T
  let C := (A ∪ B)ᶜ
  have ha : A.card ≤ S.card := card_le_card_of_injOn M.left
    (fun _ h => (mem_filter.mp h).2) M.left.injective.injOn
  have hb : B.card ≤ T.card := card_le_card_of_injOn M.right
    (fun _ h => (mem_filter.mp h).2) M.right.injective.injOn
  let f := C.orderEmbOfFin rfl
  let d := (f.trans M.left).trans (Fin.castOrderIso (mark_len u S false).symm).toOrderEmbedding
  let g := (f.trans M.right).trans (Fin.castOrderIso (mark_len v T true).symm).toOrderEmbedding
  have hh : C.card ≤ best (mark u S false) (mark v T true) := by
    refine le_best ⟨d,g,?_⟩
    intro i
    have hi := mem_compl.mp (show f i ∈ C from C.orderEmbOfFin_mem rfl i)
    have hx : M.left (f i) ∉ S := fun h => hi (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hy : M.right (f i) ∉ T := fun h => hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    rw [mark_read,mark_read]
    change (u.get (M.left (f i)),if M.left (f i) ∈ S then some false else none) =
      (v.get (M.right (f i)),if M.right (f i) ∈ T then some true else none)
    rw [M.letters,ite_eq_right hx,ite_eq_right hy]
  have he : C.card + (A ∪ B).card = m := by rw [card_compl_add_card,Fintype.card_fin]
  have := card_union_le A B
  omega

theorem masked_scan (hs : 8 ≤ s) (hc : 0 < c) (r q : ℕ → Fin N) (o p : ℕ) (f : α → ℕ)
    (hu : regular s c r o u f) (hv : regular s c q p v f)
    (S : Finset (Fin u.length)) (T : Finset (Fin v.length))
    (hd : ∀ (i : Fin u.length) (j : Fin v.length), i ∉ S → j ∉ T → u.get i = v.get j →
      r ((o+i.val)/span s N c) ≠ q ((p+j.val)/span s N c)) :
    s * best u v ≤ 2*(u.length+v.length)+5*span s N c+s*(S.card+T.card) := by
  obtain ⟨M⟩ := attained u v
  obtain ⟨K⟩ := attained (mark u S false) (mark v T true)
  have h := scan hs hc r q o p _ (reg_mark S false hu) (reg_mark T true hv)
    (by
      intro i j he
      rw [mark_read,mark_read] at he
      obtain ⟨he,hb⟩ := Prod.mk.inj he
      refine hd _ _ ?_ ?_ he
      · intro hx
        rw [ite_eq_left hx] at hb
        split at hb <;> contradiction
      · intro hy
        rw [ite_eq_left hy] at hb
        split at hb <;> contradiction) K
  rw [mark_len,mark_len] at h
  have hl := Nat.mul_le_mul_left s (mark_match S T M)
  rw [Nat.mul_add,Nat.mul_add] at hl
  rw [Nat.mul_add s S.card]
  omega

end ToralAbC.Nested.Channel
