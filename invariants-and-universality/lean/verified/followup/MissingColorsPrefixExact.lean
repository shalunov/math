module
public import MissingColorsLowerExact
public import Mathlib.Data.Finset.Max

@[expose] public section
universe u

namespace InvariantsUniversality.MissingColors
open Cardinal Ordinal Set Order
open scoped Cardinal

theorem labels_have_a_cofinal_stage {k : Cardinal.{u}} {I E : Type u}
    [Finite I] [Nonempty I] {X : I → Type u} {pi : (i : I) → E → X i} {w : E → Rank k}
    (hw : ¬ ProjectionBounded pi w) (s : LabelScale k) (l : (i : I) → X i → Label k) :
    ∃ j : Rank k, ∀ r : Rank k, ∃ x : E, r ≤ w x ∧ ∀ i, l i (pi i x) ≤ s.bound j := by
  classical
  let _ := Fintype.ofFinite I
  by_contra no
  have hbad (j : Rank k) : ∃ r : Rank k, ∀ x : E,
      (∀ i, l i (pi i x) ≤ s.bound j) → w x < r := by
    by_contra! h
    refine no ⟨j, fun r => ?_⟩
    obtain ⟨x, hx, hr⟩ := h r
    exact ⟨x, hr, hx⟩
  let bad (j : Rank k) : Rank k := (hbad j).choose
  let h (i : I) (x : X i) : Rank k := bad (rankAt s (l i x))
  apply hw
  refine ⟨h, fun x => ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => rankAt s (l j (pi j x))) Finset.univ_nonempty
  refine ⟨i, ((hbad (rankAt s (l i (pi i x)))).choose_spec x ?_).le⟩
  intro j
  exact (le_rankAt_bound s _).trans (s.monotone (hi j (Finset.mem_univ j)))

noncomputable def prefixEncoding {k : Cardinal.{u}} (hS : k.IsStrongLimit) (s : LabelScale k)
    (j : Rank k) : Set (Stage s j) ↪ Label k :=
  ((Cardinal.le_def _ _).mp (by
    rw [Cardinal.mk_set, label_card]
    exact (hS.isStrongPrelimit (stage_card_lt hS.aleph0_le s j)).le)).some

noncomputable def prefixTarget {k : Cardinal.{u}} (hS : k.IsStrongLimit) (s : LabelScale k)
    {E : Type u} (w : E → Rank k) (b : Set (Label k)) (x : E) : Label k :=
  prefixEncoding hS s (w x) (Subtype.val ⁻¹' b)

abbrev PrefixCertificate {k : Cardinal.{u}} {I : Type u}
    (s : LabelScale k) (F : (I → Label k) → Label k) :=
  Σ j : Rank k, Rank k → Rank k × restrictedStageImage s F j

def CertificateMatches {k : Cardinal.{u}} (hS : k.IsStrongLimit) {I : Type u}
    {s : LabelScale k} {F : (I → Label k) → Label k}
    (c : PrefixCertificate s F) (b : Set (Label k)) : Prop :=
  ∀ r : Rank k, r ≤ (c.2 r).1 ∧
    ((c.2 r).2).val = prefixEncoding hS s (c.2 r).1 (Subtype.val ⁻¹' b)

theorem matching_certificate_exists {k : Cardinal.{u}} {I E : Type u}
    [Finite I] [Nonempty I] {X : I → Type u} {pi : (i : I) → E → X i} {w : E → Rank k}
    (hS : k.IsStrongLimit) (hw : ¬ ProjectionBounded pi w) (s : LabelScale k)
    (F : (I → Label k) → Label k) (b : Set (Label k))
    (h : Reads pi F (prefixTarget hS s w b)) :
    ∃ c : PrefixCertificate s F, CertificateMatches hS c b := by
  classical
  obtain ⟨l, hl⟩ := h
  obtain ⟨j, hj⟩ := labels_have_a_cofinal_stage hw s l
  let getX (r : Rank k) := (hj r).choose
  have hCode (r : Rank k) :
      prefixTarget hS s w b (getX r) ∈ restrictedStageImage s F j :=
    ⟨fun i => ⟨l i (pi i (getX r)), (hj r).choose_spec.2 i⟩, hl (getX r)⟩
  exact ⟨⟨j, fun r => (w (getX r), ⟨prefixTarget hS s w b (getX r), hCode r⟩)⟩,
    fun r => ⟨(hj r).choose_spec.1, rfl⟩⟩

theorem matching_certificate_unique {k : Cardinal.{u}} (hS : k.IsStrongLimit) {I : Type u}
    {s : LabelScale k} {F : (I → Label k) → Label k}
    {c : PrefixCertificate s F} {b b' : Set (Label k)}
    (h : CertificateMatches hS c b) (h' : CertificateMatches hS c b') : b = b' := by
  ext x
  obtain ⟨r, hx⟩ := s.covering x
  have hb : x ≤ s.bound (c.2 r).1 := hx.trans (s.monotone (h r).1)
  have e : Subtype.val ⁻¹' b = (Subtype.val ⁻¹' b' : Set (Stage s (c.2 r).1)) :=
    (prefixEncoding hS s (c.2 r).1).injective ((h r).2.symm.trans (h' r).2)
  exact (Set.ext_iff.mp e) ⟨x, hb⟩

theorem small_power_of_strongLimit {k a b : Cardinal.{u}} (hS : k.IsStrongLimit)
    (ha : a < k) (hb : b < k) : a ^ b < k := by
  refine (Cardinal.power_le_power_right (Cardinal.cantor a).le).trans_lt ?_
  rw [← Cardinal.power_mul]
  exact hS.isStrongPrelimit (Cardinal.mul_lt_of_lt hS.aleph0_le ha hb)

theorem prefixCertificate_card_le {k : Cardinal.{u}} (hk : k.IsSingular) (hS : k.IsStrongLimit)
    {I : Type u} [Finite I] (s : LabelScale k) (F : (I → Label k) → Label k) :
    #(PrefixCertificate s F) ≤ k := by
  have hr : #(Rank k) < k := (rank_card k).trans_lt hk.cof_ord_lt
  have hcell (j : Rank k) : #(Rank k → Rank k × restrictedStageImage s F j) < k := by
    rw [Cardinal.mk_arrow]
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact small_power_of_strongLimit hS
      (Cardinal.mul_lt_of_lt hk.aleph0_le hr (restrictedStageImage_card_lt hk s F j)) hr
  change #(Σ j : Rank k, Rank k → Rank k × restrictedStageImage s F j) ≤ k
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_mk_mul_iSup _).trans
    ((mul_le_mul' hr.le (ciSup_le' (fun j => (hcell j).le))).trans_eq (Cardinal.mul_eq_self hk.aleph0_le))

theorem branches_per_decoder_le {k : Cardinal.{u}} (hk : k.IsSingular) (hS : k.IsStrongLimit)
    {I E : Type u} [Finite I] [Nonempty I] {X : I → Type u}
    {pi : (i : I) → E → X i} {w : E → Rank k}
    (hw : ¬ ProjectionBounded pi w) (s : LabelScale k) (F : (I → Label k) → Label k) :
    #({b : Set (Label k) // Reads pi F (prefixTarget hS s w b)}) ≤ k := by
  classical
  let get (b : {b : Set (Label k) // Reads pi F (prefixTarget hS s w b)}) :=
    matching_certificate_exists hS hw s F b.val b.property
  let encode b := (get b).choose
  have hinj : Function.Injective encode := by
    intro a b h
    apply Subtype.ext
    have ha : CertificateMatches hS (encode a) a.val := (get a).choose_spec
    have hb : CertificateMatches hS (encode a) b.val := h.symm ▸ (get b).choose_spec
    exact matching_certificate_unique hS ha hb
  exact (Cardinal.mk_le_of_injective hinj).trans (prefixCertificate_card_le hk hS s F)

end InvariantsUniversality.MissingColors

#print axioms InvariantsUniversality.MissingColors.branches_per_decoder_le
