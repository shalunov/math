import IUDecoration

/-! Half-open positional cuts. Only the two margins of this occurrence are
deleted. No predicate on the letters in the middle word is involved. -/
noncomputable section
namespace ToralAbC.Symbolic.Spacer

variable {α : Type}

def crop (w : List α) (o L : ℕ) := (w.drop o).take L

theorem crop_length (w : List α) (o L : ℕ) :
    (crop w o L).length = min L (w.length - o) := by
  rw [crop, List.length_take, List.length_drop]

theorem crop_exact {w : List α} {o L : ℕ} (h : o + L ≤ w.length) :
    (crop w o L).length = L := by rw [crop_length]; omega

theorem crop_append (u v : List α) (o L : ℕ) :
    crop (u ++ v) o L = crop u o L ++ crop v (o - u.length) (L - (u.length - o)) := by
  unfold crop
  rw [List.drop_append, List.take_append, List.length_drop]

structure Frame (α : Type) where
  pre : List α
  body : List α
  post : List α

namespace Frame
variable (F : Frame α)

def read := F.pre ++ (F.body ++ F.post)
def margins := F.pre.length + F.post.length
def front (o L : ℕ) := crop F.pre o L
def core (o L : ℕ) := crop F.body (o - F.pre.length) (L - (F.pre.length - o))
def back (o L : ℕ) :=
  crop F.post (o - F.pre.length - F.body.length)
    (L - (F.pre.length - o) - (F.body.length - (o - F.pre.length)))

theorem split (o L : ℕ) : crop F.read o L = F.front o L ++ (F.core o L ++ F.back o L) := by
  unfold read
  rw [crop_append, crop_append]
  rfl

theorem retained (o L : ℕ) : (F.core o L).Sublist (crop F.read o L) := by
  rw [F.split]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

theorem removed (o L : ℕ) :
    (crop F.read o L).length - (F.core o L).length =
      (F.front o L).length + (F.back o L).length := by
  rw [F.split, List.length_append, List.length_append]
  omega

theorem removed_le (o L : ℕ) :
    (crop F.read o L).length - (F.core o L).length ≤ F.margins := by
  rw [F.removed, margins, front, back, crop_length, crop_length]
  omega

/-- The physical index of a retained position within the cropped list. -/
def embed (o L : ℕ) : Fin (F.core o L).length ↪o Fin (crop F.read o L).length :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨(F.front o L).length + i.val, by
      rw [F.split, List.length_append, List.length_append]
      omega⟩)
    (by
      intro i j h
      exact Nat.add_lt_add_left (Fin.lt_def.mp h) _)

theorem index_val (o L : ℕ) (i : Fin (F.core o L).length) :
    (F.embed o L i).val = (F.front o L).length + i.val := rfl

theorem in_body (o L : ℕ) (i : Fin (crop F.read o L).length) :
    (∃ j, F.embed o L j = i) ↔
    F.pre.length ≤ o + i.val ∧ o + i.val < F.pre.length + F.body.length := by
  have hi := crop_length F.read o L
  rw [show F.read.length = F.pre.length + (F.body.length + F.post.length) by rw [read, List.length_append, List.length_append]] at hi
  constructor
  · rintro ⟨j, rfl⟩
    have hj : (F.core o L).length = min (L - (F.pre.length - o)) (F.body.length - (o - F.pre.length)) := crop_length _ _ _
    rw [index_val, front, crop_length]
    omega
  · intro h
    have hf : (F.front o L).length = min L (F.pre.length - o) := crop_length _ _ _
    have hj : (F.core o L).length = min (L - (F.pre.length - o)) (F.body.length - (o - F.pre.length)) := crop_length _ _ _
    refine ⟨⟨i.val - (F.front o L).length, by omega⟩, ?_⟩
    apply Fin.ext
    rw [index_val]
    exact Nat.add_sub_of_le (by omega)

theorem embed_get (o L : ℕ) (i : Fin (F.core o L).length) :
    (F.core o L).get i = (crop F.read o L).get (F.embed o L i) := by
  have h (x : List α) (j : Fin x.length)
      (e : x = F.front o L ++ (F.core o L ++ F.back o L))
      (hj : j.val = (F.front o L).length + i.val) :
      (F.core o L).get i = x.get j := by
    subst x
    rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_right (by omega),
      List.getElem_append_left (by omega)]
    congr 1
    omega
  exact h _ _ (F.split o L) (F.index_val o L i)

end Frame
end ToralAbC.Symbolic.Spacer
