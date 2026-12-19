module
public import Terms13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n r : ℕ} {U : Set (α → ℂ)}

def Rel (b : Bool) (R : (I → ℝ) → ℝ → ℝ → Prop) :=
  ∀ {α : Type} {U : Set (α → ℂ)} {x : α → I → ℝ} {t y : α → ℝ},
    V b U x → T b U t → T b U y → Form b U (fun a => R (x a) (t a) (y a))

variable {R : (I → ℝ) → ℝ → ℝ → Prop}

theorem exists_test (h : Rel b R) : Test b (fun x t => ∃ y, R x t y) := by
  intro α U x t hx ht
  exact ex (fun a y => R (x a) (t a) y) (h (wv hx) (w ht) (fresh b _))

theorem least_rel (h : Rel b R) : Rel b (fun x t v => IsLeast {y | R x t y} v) := by
  intro α U x t y hx ht hy
  have z : Form b U (fun a => ∀ v, R (x a) (t a) v → ¬ v < y a) := by
    apply allR
    exact imp (h (wv hx) (w ht) (fresh b _)) (lt (fresh b _) (w hy)).neg
  apply ((h hx ht hy).conj z).congr
  intro a
  exact ⟨fun ⟨hr,le⟩ => ⟨hr,fun v hv => le_of_not_gt (le v hv)⟩,
    fun hh => ⟨hh.1,fun _ hv => (hh.2 hv).not_gt⟩⟩

open scoped Classical in
def first (R : (I → ℝ) → ℝ → ℝ → Prop) (x : I → ℝ) (t : ℝ) :=
  if ∃ v, IsLeast {y | R x t y} v then sInf {y | R x t y} else 0

theorem first_least {x : I → ℝ} {t y : ℝ} (h : IsLeast {v | R x t v} y) :
    first R x t = y := by
  rw [first,ite_eq_left (show ∃ z, IsLeast {v | R x t v} z from ⟨y,h⟩),h.csInf_eq]

theorem first_form (h : Rel b R) : MapR b (first R) := by
  classical
  intro α U x t y hx ht hy
  have e : Rel b (fun x t v => IsLeast {y | R x t y} v) := least_rel (R := R) h
  have hE : Test b (fun x t => ∃ v, IsLeast {y | R x t y} v) :=
    exists_test (R := fun x t v => IsLeast {y | R x t y} v) e
  apply (either (e hx ht hy) ((hE hx ht).neg.conj (eq (c 0) hy))).congr
  intro a
  by_cases hh : ∃ v, IsLeast {z | R (x a) (t a) z} v
  · obtain ⟨v,hv⟩ := hh
    rw [first_least (R := R) (x := x a) (t := t a) hv]
    exact ⟨fun H => hv.unique (H.resolve_right fun hn => hn.1 ⟨v,hv⟩),
      fun he => .inl (he ▸ hv)⟩
  rw [first,ite_eq_right hh]
  exact ⟨fun H => (H.resolve_left fun h' => hh ⟨_,h'⟩).2,fun he => .inr ⟨hh,he⟩⟩

theorem parameter_bound [Fintype I] (u : Scalar b) (h : Rel b R) :
    ∃ K, ∀ x t, interior {v | R x t v} = ∅ → Size (R x t) K := by
  let P := fun (x : Option I → ℝ) y => R (x ∘ some) (x none) y
  have H : Test b P := by
    intro α U x y hx hy
    exact h (x := fun a => x a ∘ some) (fun i => hx (some i)) (hx none) hy
  obtain ⟨K,hK⟩ := u (P := P) H
  exact ⟨K,fun x t => hK (fun i => Option.elim i t x)⟩

theorem ranks (K : ℕ) (h : Rel b R) :
    ∃ f : Fin K → (I → ℝ) → ℝ → ℝ, (∀ i, MapR b (f i)) ∧
      ∀ x t, Size (R x t) K → ∀ v, R x t v → ∃ i, f i x t = v := by
  classical
  induction K generalizing R with
  | zero =>
    refine ⟨Fin.elim0,(fun i => Fin.elim0 i),fun x t hs v hv => ?_⟩
    have := hs {v} (by simpa using hv)
    simp at this
  | succ k ih =>
    let S := fun x t v => R x t v ∧ ¬first R x t = v
    have hh : MapR b (first R) := first_form (R := R) h
    have hs : Rel b S := fun hx ht hy => (h hx ht hy).conj (hh hx ht hy).neg
    obtain ⟨f,hf,he⟩ := ih (R := S) hs
    refine ⟨Fin.cons (first R) f,?_,fun x t hb v hv => ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact first_form (R := R) h
      | succ i => rw [Fin.cons_succ]; exact hf i
    by_cases h0 : first R x t = v
    · exact ⟨0,h0⟩
    have hfin : {y | R x t y}.Finite := by
      by_contra hn
      obtain ⟨s,hs',heq⟩ := Set.Infinite.exists_subset_card_eq hn (k+2)
      have := hb s (fun _ ha => hs' ha)
      omega
    obtain ⟨y,hy⟩ := hfin.isCompact.exists_isLeast ⟨v,hv⟩
    have e := first_least (x := x) (t := t) (R := R) hy
    have hk : Size (S x t) k := by
      intro s hsub
      have hn : y ∉ s := fun hm => (hsub _ hm).2 e
      have H := hb (insert y s) (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact hy.1
        exact (hsub _ hz).1)
      rw [Finset.card_insert_of_notMem hn] at H
      omega
    obtain ⟨i,hi⟩ := he x t hk v ⟨hv,h0⟩
    exact ⟨i.succ,by simpa only [Fin.cons_succ] using hi⟩

end EAC.ResultI.Count.HP.Uniform
end
