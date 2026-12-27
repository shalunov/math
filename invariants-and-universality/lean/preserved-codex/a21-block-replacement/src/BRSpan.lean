import BRGrid
import BRBank

/-! Minimal contiguous spans are taken independently in the two words.
Every matched position of a cell is reindexed into its span. -/
noncomputable section
namespace ToralAbC.Symbolic.Replacement
open Spacer Finset
open scoped Classical

namespace Grid
variable {k n m d : ℕ} (G : Grid k n m)

def start (f : Fin k ↪o Fin d) (c : G.Used) := (f (G.first c)).val
def stop (f : Fin k ↪o Fin d) (c : G.Used) := (f (G.last c)).val + 1
def width (f : Fin k ↪o Fin d) (c : G.Used) := G.stop f c - G.start f c

theorem inside (f : Fin k ↪o Fin d) (c : G.Used) {i : Fin k} (hi : i ∈ G.group c) :
    G.start f c ≤ (f i).val ∧ (f i).val < G.stop f c :=
  ⟨f.monotone (G.bounds c hi).1, Nat.lt_succ_of_le (f.monotone (G.bounds c hi).2)⟩

theorem span_ends (f : Fin k ↪o Fin d) (c : G.Used) :
    G.start f c + G.width f c = G.stop f c := by
  have h := G.inside f c (G.first_mem c)
  unfold width
  omega

theorem span_fit (f : Fin k ↪o Fin d) (c : G.Used) :
    G.start f c + G.width f c ≤ d := by
  rw [G.span_ends]
  exact (f (G.last c)).isLt

theorem span_positive (f : Fin k ↪o Fin d) (c : G.Used) : 0 < G.width f c := by
  have h := G.inside f c (G.first_mem c)
  unfold width
  omega

theorem span_sum (f : Fin k ↪o Fin d) : ∑ c : G.Used, G.width f c ≤ d := by
  let T (c : G.Used) := Icc (f (G.first c)).val (f (G.last c)).val
  have dis : (↑(univ : Finset G.Used) : Set G.Used).PairwiseDisjoint T := by
    intro c _ e _ hne
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨a, b⟩ := mem_Icc.mp hi
    obtain ⟨p, q⟩ := mem_Icc.mp hj
    rcases G.ordered hne with h | h
    · exact (Nat.not_lt.mpr (p.trans b)) (f.strictMono h)
    · exact (Nat.not_lt.mpr (a.trans q)) (f.strictMono h)
  have sub : univ.biUnion T ⊆ range d := by
    intro i hi
    obtain ⟨c, _, h⟩ := mem_biUnion.mp hi
    exact mem_range.mpr ((mem_Icc.mp h).2.trans_lt (f (G.last c)).isLt)
  have h := card_le_card sub
  rw [card_biUnion dis, card_range] at h
  simpa only [T, Nat.card_Icc, width, stop, start] using h

variable {B I : Type} {u v : List B}

def slice (u : List B) (f : Fin k ↪o Fin u.length) (c : G.Used) :=
  crop u (G.start f c) (G.width f c)

theorem slice_len (f : Fin k ↪o Fin u.length) (c : G.Used) :
    (G.slice u f c).length = G.width f c := crop_exact (G.span_fit f c)

def enum (c : G.Used) := (G.group c).orderEmbOfFin rfl

theorem enum_mem (c : G.Used) (i) : G.enum c i ∈ G.group c :=
  (G.group c).orderEmbOfFin_mem rfl i

def reindex (u : List B) (f : Fin k ↪o Fin u.length) (c : G.Used) :
    Fin (G.group c).card ↪o Fin (G.slice u f c).length :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨(f (G.enum c i)).val - G.start f c, by
      have h := G.inside f c (G.enum_mem c i)
      have hs := G.span_ends f c
      rw [G.slice_len]
      omega⟩)
    (by
      intro i j h
      have ht := G.inside f c (G.enum_mem c i)
      have hlt : (f (G.enum c i)).val < (f (G.enum c j)).val :=
        f.strictMono ((G.enum c).strictMono h)
      apply Fin.lt_def.mpr
      dsimp
      omega)

theorem slice_get (f : Fin k ↪o Fin u.length) (c : G.Used) (i) :
    (G.slice u f c).get (G.reindex u f c i) = u.get (f (G.enum c i)) := by
  have h := G.inside f c (G.enum_mem c i)
  rw [List.get_eq_getElem, List.get_eq_getElem]
  unfold slice crop
  rw [List.getElem_take, List.getElem_drop]
  congr 1
  exact Nat.add_sub_of_le h.1

def cellMatch (M : Match u v k) (c : G.Used) :
    Match (G.slice u M.left c) (G.slice v M.right c) (G.group c).card :=
  ⟨G.reindex u M.left c, G.reindex v M.right c, fun i => by
    rw [G.slice_get, G.slice_get, M.letters]⟩

theorem slice_old {L : ℕ} (X : Bank I B L) (xs : List I) (hL : 0 < L)
    (f : Fin k ↪o Fin (X.run xs).length) (c : G.Used) (r : Fin xs.length)
    (h : ∀ i ∈ G.group c, X.index hL xs (f i) = r) :
    ∃ o, o + G.width f c ≤ (X.word (xs.get r)).length ∧
      G.slice (X.run xs) f c = crop (X.word (xs.get r)) o (G.width f c) := by
  have hlo : r.val * L ≤ G.start f c := (X.interval hL (h _ (G.first_mem c))).1
  have hhi : G.stop f c ≤ r.val * L + L := (X.interval hL (h _ (G.last_mem c))).2
  have he := G.span_ends f c
  refine ⟨G.start f c - r.val * L, by rw [X.size]; omega, ?_⟩
  rw [← X.one xs r, slice]
  unfold crop
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.add_sub_of_le hlo, min_eq_left (by omega)]

end Grid
end ToralAbC.Symbolic.Replacement
