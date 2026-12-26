import IU1637Interpretation

/-!
# §16.3.7 — fixed supports on Add(ρ, θ)

The inverse column map assigns every actual bit to a word. Only coordinates
in deciding antichains are counted. In particular the cost of a whole probe
map depends on the number of arguments, independently of the label type.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

universe u v

namespace IU1637
open Cardinal Order Set EastonGround IU1637Cohen

variable {ρ lam κ θ : Cardinal.{u}} {M : Type u}

/-- Record the images of domains under any grouping of coordinates.
One predense deciding antichain suffices at each argument. -/
theorem partition_support {X Y I : Type u} {Z : Type v} {μ : Cardinal.{u}}
    (hρ : ℵ₀ ≤ ρ)
    (cc : DeltaCount.ChainCondition (succ ρ) (@SparseNames.Compatible (Cond ρ X) _))
    (f : X → Y) (hμ : ρ ≤ μ) (hI : #I ≤ μ) (G : I → Z → PosetRO (Cond ρ X))
    (total : ∀ i, (⨆ z, G i z) = ⊤)
    (unique : ∀ i z w, z ≠ w → Disjoint (G i z) (G i w)) :
    ∃ S : Set Y, #S ≤ μ ∧ ∀ i z, Supported (f ⁻¹' S) (G i z) := by
  classical
  have ant (i : I) := SparseNames.exists_deciding_antichain
    (fun p : Cond ρ X => ∃ z, condition p ≤ G i z) (by
      intro p
      exact condition_choose (D := G i) (p := p) (by rw [total]; exact le_top))
  choose A dec pairwise hit using ant
  let S := ⋃ i, ⋃ q : A i, f '' dom q.val
  have reg := isRegular_succ (hρ.trans hμ)
  have small : #S ≤ μ := by
    apply lt_succ_iff.mp
    refine (card_iUnion_lt_iff_forall_of_isRegular reg (lt_succ_iff.mpr hI)).2 ?_
    intro i
    have hc : #(A i) ≤ μ := (lt_succ_iff.mp (cc _ (pairwise i))).trans hμ
    refine (card_iUnion_lt_iff_forall_of_isRegular reg (lt_succ_iff.mpr hc)).2 ?_
    exact fun q => (mk_image_le.trans_lt q.val.small).trans_le (hμ.trans (lt_succ _).le)
  have kept (i : I) (d : Cond ρ X) (hd : d ∈ A i) : Retains (f ⁻¹' S) d :=
    fun x hx => mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨⟨d, hd⟩, ⟨x, hx, rfl⟩⟩⟩
  refine ⟨S, small, ?_⟩
  intro i z p hp
  apply (condition_le_iff _ _).2
  apply (regularize_roSet _ _).1
  intro q hq
  obtain ⟨d, hd, s, hsq, hsd⟩ := hit i q
  obtain ⟨w, hw⟩ := dec i d hd
  have hsp : project (f ⁻¹' S) s ≤ project (f ⁻¹' S) p :=
    (project_le_iff _ _).2 (hsq.trans hq)
  obtain ⟨t, htp, hts, _⟩ := lift_refinement hρ p _ hsp
  have htd : t ≤ d := hts.trans ((project_le_iff s ⟨d, kept i d hd⟩).2 hsd)
  have hwz : w = z := by
    by_contra hne
    have he : condition t ≤ G i w ⊓ G i z :=
      le_inf ((condition_mono htd).trans hw) ((condition_mono htp).trans hp)
    rw [disjoint_iff.mp (unique i w z hne)] at he
    exact positive t (bot_unique he)
  subst w
  exact ⟨s, hsq, (condition_le_iff _ _).1 ((condition_mono hsd).trans hw)⟩

/-- The word at (y,j) is the literal Add column e(y,j). -/
noncomputable def addWords (e : Word ρ θ ≃ Carrier θ) : Words (AddPoset ρ θ) ρ θ :=
  fun y j r => bit ρ (e (y, j), r)

/-- Retain every bit of every column corresponding to S. -/
def addCoords (e : Word ρ θ ≃ Carrier θ) (S : Set (Word ρ θ)) :
    Set (Carrier θ × Carrier ρ) := (e.symm ∘ Prod.fst) ⁻¹' S

/-- The order isomorphism supplies a fresh bit in the specified column.
The original restriction of p reduces both opposite decisions. -/
theorem add_split (hρ : ℵ₀ ≤ ρ) (h : Radii ρ lam κ θ) (S : Set (Word ρ θ)) :
    Split (addWords (columns hρ h)) S {p | Retains (addCoords (columns hρ h) S) p} := by
  intro y j out p
  obtain ⟨r, hr⟩ := fresh_in_column ((addIso hρ h).symm p) (y, j)
  let x := (columns hρ h (y, j), r)
  have fresh : x ∉ dom p := by
    intro hx
    obtain ⟨b, hb⟩ := mem_dom.mp hx
    apply hr
    refine mem_dom.mpr ⟨b, (addIso_entry hρ h _ (y, j) r b).mp ?_⟩
    rw [OrderIso.apply_symm_apply]
    exact hb
  have omitted : x ∉ addCoords (columns hρ h) S := by
    change (columns hρ h).symm (columns hρ h (y, j)) ∉ S
    rwa [Equiv.symm_apply_apply]
  exact ⟨r, put hρ p x fresh false, put hρ p x fresh true,
    put_le hρ p x fresh false, put_le hρ p x fresh true,
    bit_false (put_bit hρ p x fresh false), bit_true (put_bit hρ p x fresh true),
    project (addCoords (columns hρ h) S) p,
    fun q hq => common_reduction hρ p x fresh omitted q hq false,
    fun q hq => common_reduction hρ p x fresh omitted q hq true⟩

/-- The κ by κ bits of a single host have a common ground support. -/
theorem add_table_support (hρ : ℵ₀ ≤ ρ) (hρκ : ρ ≤ κ)
    (cc : DeltaCount.ChainCondition (succ ρ) (@SparseNames.Compatible (AddPoset ρ θ) _))
    (e : Word ρ θ ≃ Carrier θ) (A : Table (AddPoset ρ θ) κ) :
    ∃ S : Set (Word ρ θ), #S ≤ κ ∧ ∀ k l, Supported (addCoords e S) (A k l) := by
  have hI : #(Carrier κ × Carrier κ) ≤ κ := by
    simp only [Carrier, mk_prod, lift_id, mk_ord_toType]
    exact (mul_eq_self (hρ.trans hρκ)).le
  let G (i : Carrier κ × Carrier κ) (b : Bool) :=
    if b then A i.1 i.2 else (A i.1 i.2)ᶜ
  have total (i : Carrier κ × Carrier κ) : (⨆ b, G i b) = ⊤ := by
    apply top_unique
    calc
      ⊤ = A i.1 i.2 ⊔ (A i.1 i.2)ᶜ := sup_compl_eq_top.symm
      _ ≤ ⨆ b, G i b := sup_le (le_iSup (G i) true) (le_iSup (G i) false)
  have unique (i : Carrier κ × Carrier κ) (b c : Bool) (hne : b ≠ c) :
      Disjoint (G i b) (G i c) := by
    cases b <;> cases c
    · exact (hne rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (hne rfl).elim
  obtain ⟨S, hS, hs⟩ := partition_support hρ cc (e.symm ∘ Prod.fst) hρκ hI G total unique
  exact ⟨S, hS, fun k l => hs (k, l) true⟩

/-- Only the ρ probe arguments contribute to this bound. -/
theorem add_probe_support (hρ : ℵ₀ ≤ ρ)
    (cc : DeltaCount.ChainCondition (succ ρ) (@SparseNames.Compatible (AddPoset ρ θ) _))
    (e : Word ρ θ ≃ Carrier θ) (G : Labels (AddPoset ρ θ) ρ κ) :
    ∃ U : Set (Word ρ θ), #U ≤ ρ ∧ ∀ r l, Supported (addCoords e U) (G.cell r l) :=
  partition_support hρ cc (e.symm ∘ Prod.fst) le_rfl (mk_ord_toType ρ).le
    G.cell G.total G.unique

/-- Retain a fixed host support. The second subforcing is chosen only
when a probe map is supplied, and enlarges the first by at most ρ words. -/
theorem add_retention (hρ : ℵ₀ ≤ ρ) (h : Radii ρ lam κ θ)
    (cc : DeltaCount.ChainCondition (succ ρ) (@SparseNames.Compatible (AddPoset ρ θ) _))
    (A : Table (AddPoset ρ θ) κ) (S : Set (Word ρ θ)) (hS : #S ≤ κ)
    (hs : ∀ k l, Supported (addCoords (columns hρ h) S) (A k l)) :
    Retention (addWords (columns hρ h)) A S := by
  let e := columns hρ h
  refine ⟨hS, {p | Retains (addCoords e S) p}, complete_retained hρ _,
    fun k l => readable_of_supported hρ (hs k l), add_split hρ h S, ?_⟩
  intro G
  obtain ⟨U, hU, hu⟩ := add_probe_support hρ cc e G
  have incl : addCoords e S ⊆ addCoords e (S ∪ U) := preimage_mono subset_union_left
  have incl' : addCoords e U ⊆ addCoords e (S ∪ U) := preimage_mono subset_union_right
  exact ⟨U, hU, {p | Retains (addCoords e (S ∪ U)) p},
    fun _ hp => Set.Subset.trans hp incl, complete_retained hρ _,
    fun k l => readable_of_supported hρ ((hs k l).mono incl),
    fun r l => readable_of_supported hρ ((hu r l).mono incl'), add_split hρ h (S ∪ U)⟩

/-- A fixed family of supports, chosen before any guest or probe names.
Both the raw coordinate support and the complete-subforcing data are exposed. -/
theorem add_fixed_supports (hρ : ρ.IsRegular) (h : Radii ρ lam κ θ)
    (hpow : ρ ^< ρ ≤ ρ) (H : M → Table (AddPoset ρ θ) κ) :
    ∃ S : M → Set (Word ρ θ), (∀ m, #(S m) ≤ κ) ∧
      (∀ m k l, Supported (addCoords (columns hρ.aleph0_le h) (S m)) (H m k l)) ∧
      (∀ m, Retention (addWords (columns hρ.aleph0_le h)) (H m) (S m)) := by
  have hρκ := ((lt_succ ρ).le.trans h.repeats).trans h.guest
  have cc : DeltaCount.ChainCondition (succ ρ) (@SparseNames.Compatible (AddPoset ρ θ) _) :=
    chainCondition hρ hpow
  choose S hS hs using fun m => add_table_support hρ.aleph0_le hρκ cc (columns hρ.aleph0_le h) (H m)
  exact ⟨S, hS, hs, fun m => add_retention hρ.aleph0_le h cc (H m) (S m) (hS m) (hs m)⟩

theorem add_supports (hρ : ρ.IsRegular) (h : Radii ρ lam κ θ) (hpow : ρ ^< ρ ≤ ρ)
    (H : M → Table (AddPoset ρ θ) κ) :
    ∃ W : Words (AddPoset ρ θ) ρ θ, Supports W H := by
  obtain ⟨S, _, _, hret⟩ := add_fixed_supports hρ h hpow H
  exact ⟨addWords (columns hρ.aleph0_le h), fun m => ⟨S m, hret m⟩⟩

end IU1637
