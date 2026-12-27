import CHRoot

/-! Divide a true increasing matching at an arbitrary prescribed
left-hand position. The right-hand cut is recovered from that matching. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
open Finset
open scoped Classical

variable {A : Type} {u v : List A} {m : ℕ}

theorem slice_emb (u : List A) (f : Fin m ↪o Fin u.length)
    (S : Finset (Fin m)) (o t : ℕ) (h : o+t ≤ u.length)
    (hs : ∀ i ∈ S, o ≤ (f i).val ∧ (f i).val < o+t) :
    ∃ d : Fin S.card ↪o Fin (crop u o t).length,
      ∀ i, (crop u o t).get (d i) = u.get (f (S.orderEmbOfFin rfl i)) := by
  let g : Fin S.card ↪o Fin u.length := (S.orderEmbOfFin rfl).trans f
  have hg (i) : o ≤ (g i).val ∧ (g i).val < o+t :=
    hs _ (S.orderEmbOfFin_mem rfl i)
  let d := fun i => (⟨(g i).val-o,by rw [crop_exact h]; have := hg i; omega⟩ : Fin (crop u o t).length)
  have hd : StrictMono d := by
    intro i j hij
    have hh := Fin.lt_def.mp (g.strictMono hij)
    have := hg i
    apply Fin.lt_def.mpr
    change (g i).val-o < (g j).val-o
    omega
  refine ⟨OrderEmbedding.ofStrictMono d hd,?_⟩
  intro i
  change (crop u o t).get (d i) = u.get (g i)
  have ht : o + (d i).val = (g i).val := Nat.add_sub_of_le (hg i).1
  have he := DepthOne.crop_at u o t (d i).val ((d i).isLt.trans_eq (crop_exact h))
  rw [ht,List.getElem?_eq_getElem (d i).isLt,List.getElem?_eq_getElem (g i).isLt] at he
  exact Option.some.inj he.symm

theorem slice_match (M : Match u v m) (S : Finset (Fin m)) (o a p b : ℕ)
    (h : o+a ≤ u.length) (h' : p+b ≤ v.length)
    (hx : ∀ i ∈ S, o ≤ (M.left i).val ∧ (M.left i).val < o+a)
    (hy : ∀ i ∈ S, p ≤ (M.right i).val ∧ (M.right i).val < p+b) :
    S.card ≤ best (crop u o a) (crop v p b) := by
  obtain ⟨d,hd⟩ := slice_emb u M.left S o a h hx
  obtain ⟨g,hg⟩ := slice_emb v M.right S p b h' hy
  exact le_best ⟨d,g,fun i => (hd i).trans ((M.letters _).trans (hg i).symm)⟩

theorem split_best (a : ℕ) (ha : a ≤ u.length) :
    ∃ p ≤ v.length, best u v ≤ best (crop u 0 a) (crop v 0 p) +
      best (crop u a (u.length-a)) (crop v p (v.length-p)) := by
  obtain ⟨M⟩ := attained u v
  let S := univ.filter fun i => (M.left i).val < a
  let p := S.sup fun i => (M.right i).val+1
  have hp : p ≤ v.length := Finset.sup_le fun i _ => (M.right i).isLt
  have hs := slice_match M S 0 a 0 p (by omega) (by omega)
    (fun i hi => ⟨Nat.zero_le _,by rw [zero_add]; exact (mem_filter.mp hi).2⟩)
    (fun i hi => ⟨Nat.zero_le _,by rw [zero_add]; exact le_sup (f:=fun j => (M.right j).val+1) hi⟩)
  have ht := slice_match M Sᶜ a (u.length-a) p (v.length-p) (by omega) (by omega)
    (by
      intro i hi
      have hx : a ≤ (M.left i).val :=
        not_lt.mp fun hh => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,hh⟩)
      exact ⟨hx,by rw [Nat.add_sub_of_le ha]; exact (M.left i).isLt⟩)
    (by
      intro i hi
      refine ⟨Finset.sup_le fun j hj => ?_,by rw [Nat.add_sub_of_le hp]; exact (M.right i).isLt⟩
      have hx : a ≤ (M.left i).val :=
        not_lt.mp fun hh => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,hh⟩)
      have hh : (M.left j).val < a := (mem_filter.mp hj).2
      exact Fin.lt_def.mp (M.right.strictMono (M.left.lt_iff_lt.mp (Fin.lt_def.mpr (hh.trans_le hx)))))
  have h : S.card + Sᶜ.card = best u v := by rw [card_add_card_compl,Fintype.card_fin]
  exact ⟨p,hp,h.symm.le.trans (Nat.add_le_add hs ht)⟩

end ToralAbC.Nested.Channel
