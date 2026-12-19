module
public import Pieces8
@[expose] public section
noncomputable section
open Set Metric
namespace EAC.ResultI.Count.HP.Local

variable {n : ℕ} {P : Space n → ℝ → Prop} {α : Type} {U : Set (α → ℂ)}

theorem either {p q : α → Prop} (hp : Pred U p) (hq : Pred U q) :
    Pred U (fun a => p a ∨ q a) := (hp.neg.conj hq.neg).neg.congr fun _ => by tauto

theorem inside_binary (hp : Binary P) : Binary (fun x t => t ∈ interior {s | P x s}) := by
  intro α U x t hx ht
  let Q := fun a r => 0 < r ∧ ∀ s, dist s (t a) < r → P (x a) s
  have h : Pred U (fun a => ∃ r, Q a r) := by
    apply exR Q
    have r := read_tuple U 1 0
    refine (lt (lit 0) r).conj ?_
    apply allR (fun (a : α × Point 1) s => dist s (t a.1) < readV a.2 0 → P (x a.1) s)
    have s := read_tuple (extra U 1) 1 0
    exact impl (close s (wc (wc ht 1) 1) (wc r 1)) (hp (wv (wv hx 1) 1) s)
  apply h.congr
  intro a
  change (∃ r, Q a r) ↔ t a ∈ interior {s | P (x a) s}
  rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff]
  exact ⟨fun ⟨r,hr,hs⟩ => ⟨r,hr,fun _ h => hs _ h⟩,
    fun ⟨r,hr,hs⟩ => ⟨r,hr,fun _ h => hs h⟩⟩

def edge (P : Space n → ℝ → Prop) (x : Space n) (t : ℝ) :=
  t = 0 ∨ t = 1 ∨ (t ∉ interior {s | P x s} ∧ t ∉ interior {s | ¬P x s})

theorem edge_binary (hp : Binary P) : Binary (edge P) := by
  have hn : Binary (fun x t => ¬ P x t) := fun hx ht => (hp hx ht).neg
  intro α U x t hx ht
  exact either (eq ht (lit 0)) (either (eq ht (lit 1))
    (((inside_binary hp hx ht).neg).conj (inside_binary (P := fun x t => ¬ P x t) hn hx ht).neg))

theorem rim (u : Unary) (hp : Binary P) (x : Space n) :
    ({t | P x t} \ interior {t | P x t}).Finite := by
  have hr : Binary (fun x t => P x t ∧ t ∉ interior {s | P x s}) :=
    fun hx ht => (hp hx ht).conj (inside_binary hp hx ht).neg
  apply fiber_finite u hr x
  exact eq_empty_iff_forall_notMem.mpr fun _ ht =>
    (interior_subset ht).2 (interior_mono sdiff_subset ht)

theorem edge_finite (u : Unary) (hp : Binary P) (x : Space n) :
    {t | edge P x t}.Finite := by
  have hn : Binary (fun x t => ¬ P x t) := fun hx ht => (hp hx ht).neg
  apply ((finite_singleton 0).union ((finite_singleton 1).union ((rim u hp x).union
    (rim (P := fun x t => ¬ P x t) u hn x)))).subset
  rintro t (h|h|⟨ha,hb⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr (by
    by_cases h : P x t
    · exact Or.inl ⟨h,ha⟩
    exact Or.inr ⟨h,hb⟩))

theorem edge_size (u : Unary) (hp : Binary P) :
    ∃ K, ∀ x, Size (edge P x) K := by
  obtain ⟨K,hK⟩ := u (edge_binary hp)
  refine ⟨K,fun x => hK x ?_⟩
  by_contra hn
  obtain ⟨a,b,hab,h⟩ := isOpen_interior.exists_Ioo_subset (nonempty_iff_ne_empty.mpr hn)
  exact Ioo_infinite hab ((edge_finite u hp x).subset (h.trans interior_subset))

theorem edge_or_gap (u : Unary) (hp : Binary P) (x : Space n) (t : ℝ)
    (ht : t ∈ Ioo (0:ℝ) 1) (h : P x t) :
    edge P x t ∨ ∃ a b, edge P x a ∧ edge P x b ∧ t ∈ Ioo a b ∧ ∀ y ∈ Ioo a b, P x y := by
  by_cases he : edge P x t
  · exact Or.inl he
  right
  have hfin := edge_finite u hp x
  obtain ⟨a,⟨ha,hat⟩,hmax⟩ := ((hfin.inter_of_left (Iio t)).isCompact).exists_isGreatest
    ⟨0,Or.inl rfl,ht.1⟩
  obtain ⟨b,⟨hb,hbt⟩,hmin⟩ := ((hfin.inter_of_left (Ioi t)).isCompact).exists_isLeast
    ⟨1,Or.inr (Or.inl rfl),ht.2⟩
  have hsub : Ioo a b ⊆ interior {s | P x s} ∪ interior {s | ¬ P x s} := by
    intro y hy
    by_contra hno
    have hey : edge P x y :=
      Or.inr (Or.inr ⟨fun h => hno (.inl h),fun h => hno (.inr h)⟩)
    rcases lt_trichotomy y t with hlt|rfl|hgt
    · exact hy.1.not_ge (hmax ⟨hey,hlt⟩)
    · exact he hey
    exact hy.2.not_ge (hmin ⟨hey,hgt⟩)
  have hj : Disjoint (interior {s | P x s}) (interior {s | ¬ P x s}) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => (interior_subset h₂) (interior_subset h₁)
  refine ⟨a,b,ha,hb,⟨hat,hbt⟩,?_⟩
  rcases isPreconnected_Ioo.subset_or_subset isOpen_interior isOpen_interior hj hsub with hh|hh
  · exact fun _ hy => interior_subset (hh hy)
  exact False.elim ((interior_subset (hh ⟨hat,hbt⟩)) h)
end EAC.ResultI.Count.HP.Local
end
