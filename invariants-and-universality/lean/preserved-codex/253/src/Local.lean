import Base

/-! Local category arguments for Least-Supports, lemma ls:injective. -/

open Set Filter TopologicalSpace
open scoped Topology

namespace LS

variable {J : Type} {Y : Type*} {f : X J → Y}
variable {D E : Finset (J × ℕ)} {j : J} {m n : ℕ} {U V W : Set (X J)}

/-- The neighbourhood here is in the full subgroup supported on D. -/
def L (f : X J → Y) (D : Finset (J × ℕ)) : Set (X J) :=
  {x | ∀ᶠ h : H D in 𝓝 0, f (x + h.val) = f x}

def Flat (f : X J → Y) (j : J) (m : ℕ) (U : Set (X J)) : Prop :=
  IsOpen U ∧ U.Nonempty ∧ ∀ n > m, IsMeagre (U \ L f (block j m n))

def good (f : X J → Y) (j : J) : Set (X J) :=
  {x | ∃ m U, x ∈ U ∧ Flat f j m U}

def bad (f : X J → Y) (j : J) : Set (X J) :=
  (closure (good f j))ᶜ

theorem isOpen_good (f : X J → Y) (j : J) : IsOpen (good f j) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨m, U, hx, hu⟩
  exact mem_of_superset (hu.1.mem_nhds hx) fun _ hy => ⟨m, U, hy, hu⟩

theorem isOpen_bad (f : X J → Y) (j : J) : IsOpen (bad f j) :=
  isClosed_closure.isOpen_compl

theorem L_anti (h : D ⊆ E) : L f E ⊆ L f D := by
  intro x hx
  let i : H D → H E := fun u => ⟨u.val, H_mono h u.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have ht : Tendsto i (𝓝 0) (𝓝 0) := hi.tendsto 0
  exact ht.eventually hx

theorem Flat.mono (h : Flat f j m U) (hm : m ≤ n) : Flat f j n U := by
  refine ⟨h.1, h.2.1, fun k hk => (h.2.2 k (hm.trans_lt hk)).mono ?_⟩
  have hs : block j n k ⊆ block j m k := by
    intro d hd
    obtain ⟨hj, hl, hr⟩ := mem_block.mp hd
    exact mem_block.mpr ⟨hj, hm.trans hl, hr⟩
  exact fun _ hx => ⟨hx.1, fun hx' => hx.2 (L_anti hs hx')⟩

def test (f : X J → Y) {D : Finset (J × ℕ)} (T : Set (H D)) : Set (X J) :=
  {x | ∀ h ∈ T, f (x + h.val) = f x}

theorem L_eq_tests {B : ℕ → Set (H D)} (hb : (𝓝 0).HasAntitoneBasis B) :
    L f D = ⋃ k, test f (B k) := by
  ext x
  rw [mem_iUnion]
  exact hb.mem_iff

variable [TopologicalSpace Y] [T2Space Y]

theorem isClosed_test (hf : Continuous f) (T : Set (H D)) : IsClosed (test f T) := by
  simp only [test, ofPred_forall]
  exact isClosed_iInter fun h => isClosed_iInter fun _ =>
    isClosed_eq (hf.comp (continuous_id.add continuous_const)) hf

variable [Countable J]

theorem clopen_basis (D : Finset (J × ℕ)) :
    ∃ B : ℕ → Set (H D), (∀ k, IsClopen (B k) ∧ 0 ∈ B k) ∧
      (𝓝 0).HasAntitoneBasis B := by
  let : FirstCountableTopology (H D) :=
    firstCountableTopology_induced (H D) (X J) Subtype.val
  exact (nhds_basis_isClopen (0 : H D)).exists_antitone_subbasis

/-- The Fσ presentation by closed tests, without any measurability hypothesis. -/
theorem L_Fsigma (hf : Continuous f) (D : Finset (J × ℕ)) :
    ∃ C : ℕ → Set (X J), (∀ k, IsClosed (C k)) ∧ L f D = ⋃ k, C k := by
  obtain ⟨B, _, hb⟩ := clopen_basis D
  exact ⟨fun k => test f (B k), fun _ => isClosed_test hf _, L_eq_tests hb⟩

theorem isGδ_compl_L (hf : Continuous f) (D : Finset (J × ℕ)) : IsGδ (L f D)ᶜ := by
  obtain ⟨C, hc, h⟩ := L_Fsigma hf D
  rw [h, compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun k => (hc k).isOpen_compl

omit [Countable J] in
/-- Outside the union of interiors, points satisfying a test lie on its frontier. -/
theorem meagre_outside_tests (hf : Continuous f) {B : ℕ → Set (H D)}
    (hb : (𝓝 0).HasAntitoneBasis B) :
    IsMeagre (L f D \ ⋃ k, interior (test f (B k))) := by
  have hfr : IsMeagre (⋃ k, frontier (test f (B k))) :=
    isMeagre_iUnion fun k =>
      (isClosed_frontier.isNowhereDense_iff.mpr (interior_frontier (isClosed_test hf _))).isMeagre
  apply hfr.mono
  rw [L_eq_tests hb]
  rintro x ⟨hx, hx'⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨k, subset_closure hk, fun h => hx' (mem_iUnion.mpr ⟨k, h⟩)⟩

omit [Countable J] in
/-- Fact 1 for any countable decreasing neighbourhood basis at zero. -/
theorem dense_interiors (hf : Continuous f) (ho : IsOpen U)
    (h : IsMeagre (U \ L f D)) {B : ℕ → Set (H D)} (hb : (𝓝 0).HasAntitoneBasis B) :
    U ⊆ closure (⋃ k, interior (test f (B k))) := by
  intro x hx
  rw [mem_closure_iff]
  intro W hw hxw
  by_contra hn
  apply not_isMeagre_of_isOpen (hw.inter ho) ⟨x, hxw, hx⟩
  apply (h.union (meagre_outside_tests hf hb)).mono
  intro y hy
  by_cases hl : y ∈ L f D
  · exact Or.inr ⟨hl, fun ht => hn ⟨y, hy.1, ht⟩⟩
  · exact Or.inl ⟨hy.2, hl⟩

theorem flat_shrink (hf : Continuous f) (h : Flat f j m U)
    (ho : IsOpen W) (hne : W.Nonempty) (hw : W ⊆ U)
    (hD : D ⊆ block j m n) (hm : m < n) :
    ∃ V, IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧
      ∀ᶠ u : H D in 𝓝 0, ∀ x ∈ V, f (x + u.val) = f x := by
  obtain ⟨B, _, hb⟩ := clopen_basis D
  have hme : IsMeagre (U \ L f D) := by
    apply (h.2.2 _ hm).mono
    intro x hx
    exact ⟨hx.1, fun hl => hx.2 (L_anti hD hl)⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, htest⟩ := mem_closure_iff.mp (dense_interiors hf h.1 hme hb (hw hx)) W ho hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp htest
  refine ⟨W ∩ interior (test f (B k)), ho.inter isOpen_interior, ⟨y, hy, hk⟩,
    inter_subset_left, ?_⟩
  exact (eventually_mem_set.mpr (hb.mem k)).mono fun u hu z hz =>
    (interior_subset hz.2 : z ∈ test f (B k)) u hu

/-- Localization actually needs only that U itself is not flat at this cutoff. -/
theorem nonflat_localize (hf : Continuous f) (ho : IsOpen U) (hne : U.Nonempty)
    (h : ¬ Flat f j m U) :
    ∃ n > m, ∃ V, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ IsMeagre (V ∩ L f (block j m n)) := by
  obtain ⟨n, hn⟩ := not_forall.mp (show ¬ ∀ n > m, IsMeagre (U \ L f (block j m n))
    from fun h' => h ⟨ho, hne, h'⟩)
  obtain ⟨hmn, hnm⟩ := not_imp.mp hn
  obtain ⟨B, _, hb⟩ := clopen_basis (block j m n)
  let A := ⋃ k, interior (test f (B k))
  have ha : IsOpen A := isOpen_iUnion fun _ => isOpen_interior
  have hs : A ⊆ L f (block j m n) := by
    rw [L_eq_tests hb]
    exact iUnion_mono fun _ => interior_subset
  have hnsub : ¬ U ⊆ closure A := by
    intro hu
    apply hnm
    have hfr : IsMeagre (frontier A) := by
      rw [← frontier_compl A]
      exact (isClosed_frontier.isNowhereDense_iff.mpr
        (interior_frontier ha.isClosed_compl)).isMeagre
    apply hfr.mono
    rw [ha.frontier_eq]
    exact fun _ hx => ⟨hu hx.1, fun h' => hx.2 (hs h')⟩
  obtain ⟨x, hx, hn'⟩ := not_subset.mp hnsub
  refine ⟨n, hmn, U ∩ (closure A)ᶜ, ho.inter isClosed_closure.isOpen_compl,
    ⟨x, hx, hn'⟩, inter_subset_left, ?_⟩
  apply (meagre_outside_tests hf hb).mono
  exact fun _ hy => ⟨hy.2, fun h' => hy.1.2 (subset_closure h')⟩

theorem nonflat_shrink (hf : Continuous f) (ho : IsOpen U) (hne : U.Nonempty)
    (hbad : U ⊆ bad f j) (m : ℕ) :
    ∃ n > m, ∃ V, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ IsMeagre (V ∩ L f (block j m n)) := by
  apply nonflat_localize hf ho hne
  intro h
  obtain ⟨x, hx⟩ := hne
  exact hbad hx (subset_closure (show x ∈ good f j from ⟨m, U, hx, h⟩))

omit [Countable J] [TopologicalSpace Y] [T2Space Y] in
/-- Compare h at x with h-u at x+u. Both comparisons use the same open rectangle. -/
theorem rectangle_local {T : Set (H D)} (hD : E ⊆ D) (ho : IsOpen W)
    (ht : IsOpen T) (htn : T.Nonempty)
    (heq : ∀ x ∈ W, ∀ h ∈ T, f (x + h.val) = f x) : W ⊆ L f E := by
  intro x hx
  obtain ⟨h, hh⟩ := htn
  let i : H E → H D := fun u => ⟨u.val, H_mono hD u.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hx' : Tendsto (fun u : H E => x + u.val) (𝓝 0) (𝓝 x) :=
    (continuous_const.add continuous_subtype_val).tendsto' _ _ (add_zero x)
  have hh' : Tendsto (fun u => h - i u) (𝓝 0) (𝓝 h) :=
    (continuous_const.sub hi).tendsto' _ _ (sub_zero h)
  change ∀ᶠ u : H E in 𝓝 0, f (x + u.val) = f x
  filter_upwards [hx' (ho.mem_nhds hx), hh' (ht.mem_nhds hh)] with u hxu hhu
  calc
    f (x + u.val) = f (x + u.val + (h.val - u.val)) :=
      (heq _ hxu (h - i u) hhu).symm
    _ = f (x + h.val) := congrArg f (add_add_sub_cancel _ _ _)
    _ = f x := heq _ hx h hh

omit [Countable J] [T2Space Y] in
theorem avoid (_hf : Continuous f) (h : IsMeagre (V ∩ L f E)) (hD : E ⊆ D)
    (ho : IsOpen W) (hne : W.Nonempty) (hw : W ⊆ V)
    {T : Set (H D)} (ht : IsOpen T) (htn : T.Nonempty) :
    ∃ x ∈ W, ∃ u ∈ T, f (x + u.val) ≠ f x := by
  by_contra! heq
  apply not_isMeagre_of_isOpen ho hne
  exact h.mono (subset_inter hw (rectangle_local hD ho ht htn heq))

def coincidence (f : X J → Y) (V : Set (X J)) (D : Finset (J × ℕ)) :
    Set (V × H D) :=
  {p | f (p.1.val + p.2.val) = f p.1.val}

omit [Countable J] in
/-- Fact 2 in the relative product topology, including closedness. -/
theorem coincidence_closed_empty (hf : Continuous f) (hv : IsOpen V)
    (h : IsMeagre (V ∩ L f E)) (hD : E ⊆ D) :
    IsClosed (coincidence f V D) ∧ interior (coincidence f V D) = ∅ := by
  have hc : Continuous (fun p : V × H D => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hd : Continuous (fun p : V × H D => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  refine ⟨isClosed_eq (hf.comp (hc.add hd)) (hf.comp hc), ?_⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,u⟩ hx
  obtain ⟨W, T, hw, hxw, ht, hut, hsub⟩ :=
    mem_nhds_prod_iff'.mp (mem_interior_iff_mem_nhds.mp hx)
  have hs : Subtype.val '' W ⊆ V := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  obtain ⟨_, ⟨y, hy, rfl⟩, v, ht', hne⟩ := avoid hf h hD (hv.isOpenMap_subtype_val _ hw)
    ⟨_, x, hxw, rfl⟩ hs ht ⟨u, hut⟩
  exact hne (hsub (show (y,v) ∈ W ×ˢ T from ⟨hy, ht'⟩))

end LS
