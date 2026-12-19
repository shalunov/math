module
public import Terms13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n r : ℕ} {U : Set (α → ℂ)}

variable [Fintype I] {P : (I → ℝ) → ℝ → Prop}

def Split (P : (I → ℝ) → ℝ → Prop) (x : I → ℝ) (t : ℝ) :=
  t ∈ interior {s | P x s} ∨ t ∈ interior {s | ¬P x s}

omit [Fintype I] in
theorem inside (hp : Test b P) : Test b (fun x t => t ∈ interior {s | P x s}) := by
  intro α U x t hx ht
  let Q := fun a r => 0 < r ∧ ∀ s, dist s (t a) < r → P (x a) s
  have h : Form b U (fun a => ∃ r, Q a r) := by
    apply ex Q
    refine (lt (c 0) (fresh b _)).conj ?_
    apply allR
    exact imp (close (fresh b _) (w (w ht)) (w (fresh b _))) (hp (wv (wv hx)) (fresh b _))
  apply h.congr
  intro a
  change (∃ r, Q a r) ↔ t a ∈ interior {s | P (x a) s}
  rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff]
  exact ⟨fun ⟨r,hr,hs⟩ => ⟨r,hr,fun _ h => hs _ h⟩,
    fun ⟨r,hr,hs⟩ => ⟨r,hr,fun _ h => hs h⟩⟩

theorem small (u : Scalar b) (hp : Test b P)
    (he : ∀ x, interior {t | P x t} = ∅) :
    ∃ K : ℕ, ∀ x, ∃ s : Finset ℝ, s.card ≤ K ∧ ∀ t ∉ s, ¬P x t := by
  obtain ⟨K,hK⟩ := u (P := P) hp
  refine ⟨K,fun x => ?_⟩
  have hf : {t | P x t}.Finite := by
    by_contra h
    obtain ⟨s,hs,heq⟩ := Set.Infinite.exists_subset_card_eq h (K+1)
    have := hK x (he x) s (fun _ ha => hs ha)
    omega
  exact ⟨hf.toFinset,hK x (he x) _ (by simp), by simp⟩

def Away (Q : (I → ℝ) → ℝ → Prop) :=
  ∃ K : ℕ, ∀ x, ∃ s : Finset ℝ, s.card ≤ K ∧ ∀ t ∉ s, Q x t

theorem cuts (u : Scalar b) (hp : Test b P) : Away (Split P) := by
  classical
  have neg : Test b (fun x t => ¬P x t) := fun hx ht => (hp hx ht).neg
  have rim {R : (I → ℝ) → ℝ → Prop} (h : Test b R) :
      ∃ K : ℕ, ∀ x, ∃ s : Finset ℝ, s.card ≤ K ∧
        ∀ t ∉ s, ¬(R x t ∧ t ∉ interior {z | R x z}) := by
    apply small u (P := fun x t => R x t ∧ t ∉ interior {z | R x z})
      (fun hx ht => (h hx ht).conj (inside (P := R) h hx ht).neg)
    exact fun x => eq_empty_iff_forall_notMem.mpr fun t ht =>
      (interior_subset ht).2 (interior_mono (show {t | R x t ∧ _} ⊆ {t | R x t} from fun _ h => h.1) ht)
  obtain ⟨K,hK⟩ := rim (R := P) hp
  obtain ⟨L,hL⟩ := rim (R := fun x t => ¬P x t) neg
  refine ⟨K+L,fun x => ?_⟩
  obtain ⟨s,hs,h⟩ := hK x
  obtain ⟨v,hv,g⟩ := hL x
  refine ⟨s ∪ v,(Finset.card_union_le ..).trans (Nat.add_le_add hs hv),fun t ht => ?_⟩
  simp only [Finset.mem_union,not_or] at ht
  by_cases he : P x t
  · exact .inl (by_contra fun hn => h t ht.1 ⟨he,hn⟩)
  exact .inr (by_contra fun hn => g t ht.2 ⟨he,hn⟩)

omit [Fintype I] in
theorem fixed {a d : ℝ} {x : I → ℝ} (h : ∀ t ∈ Ioo a d, Split P x t) :
    (∀ t ∈ Ioo a d, P x t) ∨ (∀ t ∈ Ioo a d, ¬P x t) := by
  have sub : Ioo a d ⊆ interior {t | P x t} ∪ interior {t | ¬P x t} := fun t ht => h t ht
  have dis : Disjoint (interior {t | P x t}) (interior {t | ¬P x t}) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => (interior_subset h₂) (interior_subset h₁)
  rcases isPreconnected_Ioo.subset_or_subset isOpen_interior isOpen_interior dis sub with h'|h'
  · exact .inl fun _ ht => interior_subset (h' ht)
  exact .inr fun _ ht => interior_subset (h' ht)

theorem right (u : Scalar b) (hp : Test b P) (x : I → ℝ) (a : ℝ) :
    ∃ q : ℚ, a < q ∧ ((∀ t ∈ Ioo a (q:ℝ), P x t) ∨ (∀ t ∈ Ioo a (q:ℝ), ¬P x t)) := by
  classical
  obtain ⟨_,hs⟩ := cuts u (P := P) hp
  obtain ⟨s,_,he⟩ := hs x
  have hn : a ∈ (↑(s.erase a) : Set ℝ)ᶜ := by simp
  obtain ⟨l,d,⟨_,had⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (s.erase a |>.finite_toSet.isClosed.isOpen_compl.mem_nhds hn)
  obtain ⟨q,hq,hd⟩ := exists_rat_btwn had
  refine ⟨q,hq,fixed (P := P) (x := x) (fun t ht => he t fun h => ?_)⟩
  exact hsub ⟨by grind,ht.2.trans hd⟩ (Finset.mem_erase.mpr ⟨ht.1.ne',h⟩)

theorem typical (u : Scalar b) (hp : Test b P) (x : I → ℝ) :
    ∀ᶠ t in residual ℝ, Split P x t := by
  obtain ⟨_,hs⟩ := cuts u (P := P) hp
  obtain ⟨s,_,he⟩ := hs x
  have he' : interior (s : Set ℝ) = ∅ := by
    by_contra hn
    obtain ⟨a,d,had,h⟩ := isOpen_interior.exists_Ioo_subset (nonempty_iff_ne_empty.mpr hn)
    exact Ioo_infinite had (s.finite_toSet.subset (h.trans interior_subset))
  refine Filter.Eventually.mono (p := fun t => t ∉ s) (residual_of_dense_open s.finite_toSet.isClosed.isOpen_compl
    (interior_eq_empty_iff_dense_compl.mp he')) he

end EAC.ResultI.Count.HP.Uniform
end
