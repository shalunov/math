import ActualSecondSignedDTwo

/-!
# §16.3.7 — the generalized Cohen coordinates

Printed reference in shalunov/math at
6fcbf322f7427c66d562949b1380a8b2cf5c36c9, §16.3.7, lines 3429–3456.
Public Lean stock in shalunov/math at 5a85ee0f9bf56b034a0bec8ce13534fd9b281432,
invariants-and-universality/lean/verified/post-halfway/ActualSecondSignedDTwo.lean.
Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

This file treats the forcing, its coordinates and the two support bounds.
There is no ground-cover extraction or assertion of cardinal preservation.
-/

set_option autoImplicit false
set_option warningAsError true

universe u
namespace IU1637Cohen
open Cardinal Order Set

/-- A partial assignment, represented by its functional graph. -/
structure Cond (ρ : Cardinal.{u}) (X : Type u) where
  graph : Set (X × Bool)
  functional : ∀ {x b c}, (x, b) ∈ graph → (x, c) ∈ graph → b = c
  small : #(Prod.fst '' graph) < ρ

variable {X : Type u} {ρ : Cardinal.{u}}

def dom (p : Cond ρ X) : Set X := Prod.fst '' p.graph

theorem mem_dom {p : Cond ρ X} {x : X} : x ∈ dom p ↔ ∃ b, (x, b) ∈ p.graph := by
  constructor
  · rintro ⟨⟨y, b⟩, h, rfl⟩
    exact ⟨b, h⟩
  · rintro ⟨b, h⟩
    exact ⟨(x, b), h, rfl⟩

@[ext] theorem graph_ext {p q : Cond ρ X} (h : p.graph = q.graph) : p = q := by
  cases p
  cases q
  congr

/-- Stronger conditions extend the graph. -/
instance instPartialOrderCond : PartialOrder (Cond ρ X) where
  le p q := q.graph ⊆ p.graph
  le_refl _ := Subset.rfl
  le_trans _ _ _ h k := Set.Subset.trans k h
  le_antisymm _ _ h k := graph_ext (Set.Subset.antisymm k h)

theorem le_def {p q : Cond ρ X} : p ≤ q ↔ q.graph ⊆ p.graph := Iff.rfl

/-- The empty condition witnesses nonemptiness, even for an empty coordinate set. -/
def blank (hρ : ℵ₀ ≤ ρ) : Cond ρ X where
  graph := ∅
  functional := fun h => h.elim
  small := by
    rw [mk_set_eq_zero_iff.mpr (image_empty _)]
    exact aleph0_pos.trans_le hρ

theorem blank_greatest (hρ : ℵ₀ ≤ ρ) (p : Cond ρ X) : p ≤ blank hρ := empty_subset _

/-- Literal union, including all the information outside the overlap. -/
def merge (hρ : ℵ₀ ≤ ρ) (p q : Cond ρ X)
    (h : ∀ {x b c}, (x, b) ∈ p.graph → (x, c) ∈ q.graph → b = c) : Cond ρ X where
  graph := p.graph ∪ q.graph
  functional := by
    rintro x b c (hb | hb) (hc | hc)
    · exact p.functional hb hc
    · exact h hb hc
    · exact (h hc hb).symm
    · exact q.functional hb hc
  small := by
    rw [image_union]
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt hρ p.small q.small)

theorem compatible_of_agree (hρ : ℵ₀ ≤ ρ) {p q : Cond ρ X}
    (h : ∀ {x b c}, (x, b) ∈ p.graph → (x, c) ∈ q.graph → b = c) :
    SparseNames.Compatible p q :=
  ⟨merge hρ p q h, subset_union_left, subset_union_right⟩

section Reindex
variable {Z : Type u}

/-- Pull the graph back along the inverse change of coordinates. -/
def rename (e : X ≃ Z) (p : Cond ρ X) : Cond ρ Z where
  graph := {a | (e.symm a.1, a.2) ∈ p.graph}
  functional := fun hb hc => p.functional hb hc
  small := by
    refine (mk_le_mk_of_subset (t := e '' dom p) ?_).trans_lt
      (mk_image_le.trans_lt p.small)
    rintro _ ⟨⟨z, b⟩, h, rfl⟩
    exact ⟨e.symm z, mem_dom.2 ⟨b, h⟩, e.apply_symm_apply z⟩

theorem rename_entry (e : X ≃ Z) (p : Cond ρ X) (x : X) (b : Bool) :
    (e x, b) ∈ (rename e p).graph ↔ (x, b) ∈ p.graph := by
  change (e.symm (e x), b) ∈ p.graph ↔ _
  rw [e.symm_apply_apply]

theorem rename_dom (e : X ≃ Z) (p : Cond ρ X) :
    dom (rename e p) = e '' dom p := by
  ext z
  obtain ⟨x, rfl⟩ := e.surjective z
  rw [e.image_eq_preimage_symm, mem_preimage, e.symm_apply_apply, mem_dom, mem_dom]
  simp only [rename_entry]

theorem rename_inverse (e : X ≃ Z) (p : Cond ρ X) : rename e.symm (rename e p) = p := by
  apply graph_ext
  ext ⟨x, b⟩
  exact rename_entry e p x b

/-- An actual order isomorphism, with both directions acting on assignments. -/
def renameIso (ρ : Cardinal.{u}) (e : X ≃ Z) : Cond ρ X ≃o Cond ρ Z where
  toFun := rename e
  invFun := rename e.symm
  left_inv := rename_inverse e
  right_inv := rename_inverse e.symm
  map_rel_iff' := by
    intro p q
    constructor
    · intro h
      change (rename e q).graph ⊆ (rename e p).graph at h
      rintro ⟨x, b⟩ hb
      exact (rename_entry e p x b).1 (h ((rename_entry e q x b).2 hb))
    · intro h
      change q.graph ⊆ p.graph at h
      exact fun _ hb => h hb

end Reindex

/-- The standard ordinal carriers. -/
abbrev Carrier (c : Cardinal.{u}) := c.ord.ToType

/-- Ordinary Add(ρ, θ), with θ columns of length ρ. -/
abbrev AddPoset (ρ θ : Cardinal.{u}) := Cond ρ (Carrier θ × Carrier ρ)

/-- A word is indexed by a ground label and a repetition. -/
abbrev Word (ρ θ : Cardinal.{u}) := Carrier θ × Carrier (succ ρ)
abbrev Coord (ρ θ : Cardinal.{u}) := Word ρ θ × Carrier ρ
abbrev Cohen (ρ θ : Cardinal.{u}) := Cond ρ (Coord ρ θ)

variable {θ κ lam : Cardinal.{u}}

/-- The two radii are separate. No equality of λ and κ is needed. -/
structure Radii (ρ lam κ θ : Cardinal.{u}) : Prop where
  repeats : succ ρ ≤ lam
  guest : lam ≤ κ
  host : κ ≤ θ

theorem word_card (hρ : ℵ₀ ≤ ρ) (hθ : succ ρ ≤ θ) :
    #(Word ρ θ) = θ := by
  simp only [Word, Carrier, mk_prod, lift_id, mk_ord_toType]
  exact mul_eq_left ((hρ.trans (lt_succ ρ).le).trans hθ) hθ
    (aleph0_pos.trans_le (hρ.trans (lt_succ ρ).le)).ne'

/-- Both guest and host bounds absorb the repetitions, independently. -/
theorem radii_card (hρ : ℵ₀ ≤ ρ) (h : Radii ρ lam κ θ) :
    #(Word ρ lam) = lam ∧ #(Word ρ κ) = κ ∧ #(Word ρ θ) = θ :=
  ⟨word_card hρ h.repeats, word_card hρ (h.repeats.trans h.guest),
    word_card hρ ((h.repeats.trans h.guest).trans h.host)⟩

/-- The actual request T × J obeys the guest bound, including at singular λ. -/
theorem request_card (hρ : ℵ₀ ≤ ρ) (h : Radii ρ lam κ θ)
    (T : Set (Carrier θ)) (hT : #T ≤ lam) :
    #(↥T × Carrier (succ ρ)) ≤ lam := by
  simp only [Carrier, mk_prod, lift_id, mk_ord_toType]
  exact (mul_le_mul' hT h.repeats).trans_eq
    (mul_eq_self ((hρ.trans (lt_succ ρ).le).trans h.repeats))

noncomputable def columns (hρ : ℵ₀ ≤ ρ) (h : Radii ρ lam κ θ) :
    Word ρ θ ≃ Carrier θ :=
  Classical.choice (Cardinal.eq.mp ((radii_card hρ h).2.2.trans (mk_ord_toType θ).symm))

/-- Collapse the *column* product alone. The bit coordinate is fixed. -/
noncomputable def addIso (hρ : ℵ₀ ≤ ρ) (h : Radii ρ lam κ θ) :
    Cohen ρ θ ≃o AddPoset ρ θ :=
  renameIso ρ ((columns hρ h).prodCongr (Equiv.refl _))

theorem addIso_entry (hρ : ℵ₀ ≤ ρ) (h : Radii ρ lam κ θ) (p : Cohen ρ θ)
    (w : Word ρ θ) (r : Carrier ρ) (b : Bool) :
    ((columns hρ h w, r), b) ∈ (addIso hρ h p).graph ↔ ((w, r), b) ∈ p.graph :=
  rename_entry ((columns hρ h).prodCongr (Equiv.refl _)) p (w, r) b

section Projection

/-- The retained poset is a suborder of the original one. -/
def Retains (S : Set X) (p : Cond ρ X) : Prop := dom p ⊆ S
abbrev Retained (ρ : Cardinal.{u}) (S : Set X) := {p : Cond ρ X // Retains S p}

def restrict (S : Set X) (p : Cond ρ X) : Cond ρ X where
  graph := {a ∈ p.graph | a.1 ∈ S}
  functional := fun hb hc => p.functional hb.1 hc.1
  small := (mk_le_mk_of_subset (image_mono (sep_subset _ _))).trans_lt p.small

theorem restrict_dom (S : Set X) (p : Cond ρ X) : dom (restrict S p) = dom p ∩ S := by
  ext x
  rw [mem_dom, mem_inter_iff, mem_dom]
  exact ⟨fun ⟨b, hb, hs⟩ => ⟨⟨b, hb⟩, hs⟩, fun ⟨⟨b, hb⟩, hs⟩ => ⟨b, hb, hs⟩⟩

def project (S : Set X) (p : Cond ρ X) : Retained ρ S :=
  ⟨restrict S p, by
    rw [Retains, restrict_dom]
    exact inter_subset_right⟩

theorem weaken (S : Set X) (p : Cond ρ X) : p ≤ (project S p).val :=
  fun _ h => h.1

theorem project_mono (S : Set X) : Monotone (project (ρ := ρ) S) := by
  intro p q hpq a ha
  exact ⟨le_def.mp hpq ha.1, ha.2⟩

theorem project_le_iff {S : Set X} (p : Cond ρ X) (q : Retained ρ S) :
    project S p ≤ q ↔ p ≤ q.val := by
  constructor
  · exact fun h => (weaken S p).trans h
  · intro h a ha
    exact ⟨le_def.mp h ha, q.property ⟨a, ha, rfl⟩⟩

theorem project_fix {S : Set X} (q : Retained ρ S) : project S q.val = q := by
  exact le_antisymm ((project_le_iff _ _).2 le_rfl) (weaken S _)

/-- Exact lifting. The union adds just the retained refinement and keeps
every original assignment, including all information off S. -/
theorem lift_refinement (hρ : ℵ₀ ≤ ρ) {S : Set X} (p : Cond ρ X)
    (q : Retained ρ S) (h : q ≤ project S p) :
    ∃ t ≤ p, t ≤ q.val ∧ project S t = q := by
  have hsub : (restrict S p).graph ⊆ q.val.graph := h
  have agree : ∀ {x b c}, (x, b) ∈ p.graph → (x, c) ∈ q.val.graph → b = c := by
    intro x b c hb hc
    exact q.val.functional (hsub ⟨hb, q.property (mem_dom.2 ⟨c, hc⟩)⟩) hc
  let t := merge hρ p q.val agree
  have htq : t ≤ q.val := subset_union_right
  refine ⟨t, subset_union_left, htq, le_antisymm ((project_le_iff _ _).2 htq) ?_⟩
  rintro a ⟨ha | ha, hs⟩
  · exact hsub ⟨ha, hs⟩
  · exact ha

/-- Adjoin one bit to the actual graph. -/
def put (hρ : ℵ₀ ≤ ρ) (p : Cond ρ X) (x : X) (fresh : x ∉ dom p) (b : Bool) :
    Cond ρ X where
  graph := insert (x, b) p.graph
  functional := by
    rintro y c d hc hd
    rcases mem_insert_iff.mp hc with he | hcOld
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rcases mem_insert_iff.mp hd with he | hd
      · exact (Prod.mk.inj he).2.symm
      · exact (fresh (mem_dom.2 ⟨_, hd⟩)).elim
    · rcases mem_insert_iff.mp hd with he | hd
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact (fresh (mem_dom.2 ⟨_, hcOld⟩)).elim
      · exact p.functional hcOld hd
  small := by
    rw [image_insert_eq]
    exact mk_insert_le.trans_lt (add_lt_of_lt hρ p.small (one_lt_aleph0.trans_le hρ))

theorem put_le (hρ : ℵ₀ ≤ ρ) (p : Cond ρ X) (x : X) (fresh : x ∉ dom p) (b : Bool) :
    put hρ p x fresh b ≤ p := subset_insert _ _

theorem put_bit (hρ : ℵ₀ ≤ ρ) (p : Cond ρ X) (x : X) (fresh : x ∉ dom p) (b : Bool) :
    (x, b) ∈ (put hρ p x fresh b).graph := mem_insert _ _

theorem project_put (hρ : ℵ₀ ≤ ρ) {S : Set X} (p : Cond ρ X) (x : X)
    (fresh : x ∉ dom p) (out : x ∉ S) (b : Bool) :
    project S (put hρ p x fresh b) = project S p := by
  refine le_antisymm (project_mono S (put_le hρ p x fresh b)) ?_
  rintro a ⟨ha, hs⟩
  rcases mem_insert_iff.mp ha with rfl | ha
  · exact (out hs).elim
  · exact ⟨ha, hs⟩

/-- The *same* retained condition works simultaneously for both values.
Each compatibility witness may depend on the chosen value. -/
theorem common_reduction (hρ : ℵ₀ ≤ ρ) {S : Set X} (p : Cond ρ X) (x : X)
    (fresh : x ∉ dom p) (out : x ∉ S) :
    ∀ q : Retained ρ S, q ≤ project S p → ∀ b : Bool,
      SparseNames.Compatible q.val (put hρ p x fresh b) := by
  intro q hq b
  rw [← project_put hρ p x fresh out b] at hq
  obtain ⟨t, ht, htq, _⟩ := lift_refinement hρ _ q hq
  exact ⟨t, htq, ht⟩

end Projection

open EastonGround

/-- The Boolean value of a positive bit in the regular-open completion. -/
noncomputable def bit (ρ : Cardinal.{u}) (x : X) : PosetRO (Cond ρ X) :=
  ⨆ p : {p : Cond ρ X // (x, true) ∈ p.graph}, condition p.val

theorem bit_true {p : Cond ρ X} {x : X} (hp : (x, true) ∈ p.graph) :
    condition p ≤ bit ρ x :=
  le_iSup (fun p : {p : Cond ρ X // (x, true) ∈ p.graph} => condition p.val) ⟨p, hp⟩

theorem bit_false {p : Cond ρ X} {x : X} (hp : (x, false) ∈ p.graph) :
    condition p ≤ (bit ρ x)ᶜ := by
  apply le_compl_iff_disjoint_right.2
  apply disjoint_iSup_iff.2
  intro q
  apply condition_disjoint_of_incompatible
  rintro ⟨t, ht, ht'⟩
  exact Bool.false_ne_true (t.functional (le_def.mp ht hp) (le_def.mp ht' q.property))

theorem positive (p : Cond ρ X) : condition p ≠ ⊥ :=
  fun h => roSet_bot p ((condition_le_iff _ _).1 h.le)

theorem opposite_incompatible (hρ : ℵ₀ ≤ ρ) (p : Cond ρ X) (x : X)
    (fresh : x ∉ dom p) :
    ¬SparseNames.Compatible (put hρ p x fresh false) (put hρ p x fresh true) := by
  rintro ⟨t, ht, ht'⟩
  exact Bool.false_ne_true (t.functional (le_def.mp ht (put_bit hρ p x fresh false))
    (le_def.mp ht' (put_bit hρ p x fresh true)))

/-- Regularization does not give an undecided coordinate a positive decision. -/
theorem bit_true_iff (hρ : ℵ₀ ≤ ρ) (p : Cond ρ X) (x : X) :
    condition p ≤ bit ρ x ↔ (x, true) ∈ p.graph := by
  refine ⟨fun hp => ?_, bit_true⟩
  by_contra hn
  have he : ∃ q ≤ p, (x, false) ∈ q.graph := by
    by_cases hx : x ∈ dom p
    · obtain ⟨b, hb⟩ := mem_dom.1 hx
      cases b
      · exact ⟨p, le_rfl, hb⟩
      · exact (hn hb).elim
    · exact ⟨_, put_le hρ p x hx false, put_bit hρ p x hx false⟩
  obtain ⟨q, hq, hb⟩ := he
  have hle := le_inf ((condition_mono hq).trans hp) (bit_false hb)
  rw [inf_compl_eq_bot] at hle
  exact positive q (bot_unique hle)

theorem bit_false_iff (hρ : ℵ₀ ≤ ρ) (p : Cond ρ X) (x : X) :
    condition p ≤ (bit ρ x)ᶜ ↔ (x, false) ∈ p.graph := by
  refine ⟨fun hp => ?_, bit_false⟩
  by_contra hn
  have he : ∃ q ≤ p, (x, true) ∈ q.graph := by
    by_cases hx : x ∈ dom p
    · obtain ⟨b, hb⟩ := mem_dom.1 hx
      cases b
      · exact (hn hb).elim
      · exact ⟨p, le_rfl, hb⟩
    · exact ⟨_, put_le hρ p x hx true, put_bit hρ p x hx true⟩
  obtain ⟨q, hq, hb⟩ := he
  have hle := le_inf (bit_true hb) ((condition_mono hq).trans hp)
  rw [inf_compl_eq_bot] at hle
  exact positive q (bot_unique hle)

/-- The actual word/probe/bit array. -/
noncomputable def W (y : Carrier θ) (j : Carrier (succ ρ)) (r : Carrier ρ) :
    PosetRO (Cohen ρ θ) :=
  bit ρ ((y, j), r)

/-- Retaining a set of words keeps all bits of each retained word. -/
def coords (S : Set (Word ρ θ)) : Set (Coord ρ θ) := Prod.fst ⁻¹' S

theorem fresh_in_column (p : Cohen ρ θ) (w : Word ρ θ) :
    ∃ r : Carrier ρ, (w, r) ∉ dom p := by
  by_contra! h
  have hs : (univ : Set (Carrier ρ)) ⊆ Prod.snd '' dom p :=
    fun r _ => ⟨(w, r), h r, rfl⟩
  have hsmall := (mk_le_mk_of_subset hs).trans_lt (mk_image_le.trans_lt p.small)
  rw [mk_univ, show #(Carrier ρ) = ρ from mk_ord_toType _] at hsmall
  exact (lt_irrefl ρ) hsmall

/-- At *every* fresh bit of an omitted word, the two opposite decisions
have exactly the same projection. Every refinement in the retained poset
is compatible with each decision separately. -/
theorem omitted_bit (hρ : ℵ₀ ≤ ρ) (p : Cohen ρ θ) (S : Set (Word ρ θ))
    (y : Carrier θ) (j : Carrier (succ ρ)) (out : (y, j) ∉ S)
    (r : Carrier ρ) (fresh : ((y, j), r) ∉ dom p) :
    ∃ p₀ p₁ : Cohen ρ θ, p₀ ≤ p ∧ p₁ ≤ p ∧
      condition p₀ ≤ (W y j r)ᶜ ∧ condition p₁ ≤ W y j r ∧
      project (coords S) p₀ = project (coords S) p ∧
      project (coords S) p₁ = project (coords S) p ∧
      ∀ q : Retained ρ (coords S), q ≤ project (coords S) p →
        SparseNames.Compatible q.val p₀ ∧ SparseNames.Compatible q.val p₁ := by
  let x : Coord ρ θ := ((y, j), r)
  have ho : x ∉ coords S := out
  exact ⟨put hρ p x fresh false, put hρ p x fresh true,
    put_le hρ p x fresh false, put_le hρ p x fresh true,
    bit_false (put_bit hρ p x fresh false), bit_true (put_bit hρ p x fresh true),
    project_put hρ p x fresh ho false, project_put hρ p x fresh ho true,
    fun q hq => ⟨common_reduction hρ p x fresh ho q hq false,
      common_reduction hρ p x fresh ho q hq true⟩⟩

/-- The union of any descending chain of size below ρ is a condition.
Regularity controls the union of its domains. -/
theorem closedBelow (hρ : Cardinal.IsRegular ρ) :
    SparseSpectrum.ClosedBelow ρ (Cond ρ X) := by
  intro o ho f hf
  refine ⟨⟨⋃ i, (f i).graph, ?_, ?_⟩, ?_⟩
  · intro x b c hb hc
    obtain ⟨i, hi⟩ := mem_iUnion.mp hb
    obtain ⟨j, hj⟩ := mem_iUnion.mp hc
    have hi' : (f i).graph ⊆ (f (max i j)).graph := hf (le_max_left i j)
    have hj' : (f j).graph ⊆ (f (max i j)).graph := hf (le_max_right i j)
    exact (f (max i j)).functional (hi' hi) (hj' hj)
  · rw [image_iUnion]
    exact (card_iUnion_lt_iff_forall_of_isRegular hρ ((mk_toType o).trans_lt ho)).2
      (fun i => (f i).small)
  · intro i
    exact subset_iUnion (fun j => (f j).graph) i

/-- For ρ^(<ρ) ≤ ρ, thin the actual domains and count only the
Boolean assignments on the common root. -/
theorem chainCondition (hρ : Cardinal.IsRegular ρ) (hpow : ρ ^< ρ ≤ ρ) :
    DeltaCount.ChainCondition (succ ρ) (@SparseNames.Compatible (Cond ρ X) _) := by
  classical
  refine DeltaCount.cc_of_stage ?_
  intro f
  obtain ⟨T, hT, r, hr⟩ := DeltaCount.delta_general hρ hpow
    (fun i => dom (f i)) (fun i => (f i).small)
  have hlarge : ρ < #T := (lt_succ ρ).trans_eq hT.symm
  have hsmall : #r < ρ := by
    have : Nontrivial (↥T) := Cardinal.one_lt_iff_nontrivial.mp
      ((one_lt_aleph0.trans_le hρ.aleph0_le).trans hlarge)
    obtain ⟨i, j, hij⟩ := exists_pair_ne (↥T)
    have hs := DeltaCount.root_subset hr i.property j.property (fun h => hij (Subtype.ext h))
    exact (mk_le_mk_of_subset hs).trans_lt (f i).small
  let code (i : T) (x : r) : ULift.{u} Bool := ⟨decide ((x.val, true) ∈ (f i).graph)⟩
  have readBit (i : T) (x : r) {b : Bool} (hb : (x.val, b) ∈ (f i).graph) :
      (code i x).down = b := by
    cases b
    · exact decide_eq_false (fun h => Bool.false_ne_true ((f i).functional hb h))
    · exact decide_eq_true hb
  have hbool : #(ULift.{u} Bool) ≤ ρ :=
    (Cardinal.lt_aleph0_iff_finite.mpr inferInstance).le.trans hρ.aleph0_le
  have hcode : #(r → ULift.{u} Bool) ≤ ρ :=
    DeltaCount.dependent_codes_card_le hsmall hpow _ (fun _ => hbool)
  obtain ⟨i, j, hij, he⟩ := DeltaCount.collision_of_card_lt T hlarge code hcode
  have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
  refine ⟨i, j, hne, compatible_of_agree hρ.aleph0_le ?_⟩
  intro x b c hb hc
  have hx : x ∈ r := by
    rw [← hr i i.property j j.property hne]
    exact ⟨⟨(x, b), hb, rfl⟩, ⟨(x, c), hc, rfl⟩⟩
  exact (readBit i ⟨x, hx⟩ hb).symm.trans
    ((congrArg ULift.down (congrFun he ⟨x, hx⟩)).trans (readBit j ⟨x, hx⟩ hc))
section Supports

/-- Support is tested by the complete restriction above. The reverse
implication is automatic since every condition extends its restriction. -/
def Supported (S : Set X) (a : PosetRO (Cond ρ X)) : Prop :=
  ∀ p, condition p ≤ a → condition (restrict S p) ≤ a

theorem supported_bit (hρ : ℵ₀ ≤ ρ) {S : Set X} {x : X} (hx : x ∈ S) :
    Supported S (bit ρ x) :=
  fun p hp => bit_true ⟨(bit_true_iff hρ p x).1 hp, hx⟩

theorem Supported.inf {S : Set X} {a b : PosetRO (Cond ρ X)}
    (ha : Supported S a) (hb : Supported S b) : Supported S (a ⊓ b) :=
  fun p hp => le_inf (ha p (hp.trans inf_le_left)) (hb p (hp.trans inf_le_right))

theorem Supported.mono {S T : Set X} {a : PosetRO (Cond ρ X)}
    (ha : Supported S a) (h : S ⊆ T) : Supported T a :=
  fun p hp => (condition_mono (show restrict T p ≤ restrict S p from
    fun _ e => ⟨e.1, h e.2⟩)).trans (ha p hp)

/-- Closure under complement uses the lift against *every* retained refinement. -/
theorem Supported.compl (hρ : ℵ₀ ≤ ρ) {S : Set X} {a : PosetRO (Cond ρ X)}
    (ha : Supported S a) : Supported S aᶜ := by
  intro p hp
  apply (condition_le_iff _ _).2
  apply (lower_mem_hnot _ _).2
  intro q hq hqa
  have hq' : project S q ≤ project S p := (project_le_iff _ _).2 hq
  obtain ⟨t, ht, htq, _⟩ := lift_refinement hρ p _ hq'
  have hta := (condition_mono htq).trans (ha q ((condition_le_iff _ _).2 hqa))
  exact (lower_mem_hnot _ _).1 ((condition_le_iff _ _).1 hp) t ht
    ((condition_le_iff _ _).1 hta)

/-- Arbitrary joins, including joins over a probe's possible labels. -/
theorem Supported.iSup {I : Type*} (hρ : ℵ₀ ≤ ρ) {S : Set X}
    {F : I → PosetRO (Cond ρ X)} (h : ∀ i, Supported S (F i)) :
    Supported S (⨆ i, F i) := by
  intro p hp
  apply (condition_le_iff _ _).2
  apply (roSet_iSup_any _ _).2
  intro q hq
  have hq' : project S q ≤ project S p := (project_le_iff _ _).2 hq
  obtain ⟨t, ht, htq, _⟩ := lift_refinement hρ p _ hq'
  obtain ⟨u, hu, i, hui⟩ := condition_choose ((condition_mono ht).trans hp)
  have huq : project S u ≤ project S q := (project_le_iff _ _).2 (hu.trans htq)
  obtain ⟨v, hv, hvu, _⟩ := lift_refinement hρ q _ huq
  exact ⟨v, hv, i, (condition_le_iff _ _).1 ((condition_mono hvu).trans (h i u hui))⟩

/-- The chain condition used by the two name arguments. -/
def CohenCC (ρ θ : Cardinal.{u}) : Prop :=
  DeltaCount.ChainCondition (succ ρ) (@SparseNames.Compatible (Cohen ρ θ) _)

/-- A partition-valued function name, with no bound on the value type. -/
structure LabelName {I : Type u} {Z : Type*} (G : I → Z → PosetRO (Cohen ρ θ)) : Prop where
  total : ∀ i, (⨆ z, G i z) = ⊤
  unique : ∀ i z z', z ≠ z' → Disjoint (G i z) (G i z')

/-- One maximal deciding antichain per argument. Project the domains to
whole words. No summation over the set of possible labels is used. -/
theorem support_of_cc {I : Type u} {Z : Type*} {μ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ)
    (cc : CohenCC ρ θ) (hμ : ρ ≤ μ) (hI : #I ≤ μ)
    (G : I → Z → PosetRO (Cohen ρ θ)) (hG : LabelName G) :
    ∃ S : Set (Word ρ θ), #S ≤ μ ∧ ∀ i z, Supported (coords S) (G i z) := by
  classical
  have ant (i : I) := SparseNames.exists_deciding_antichain
    (fun p : Cohen ρ θ => ∃ z, condition p ≤ G i z) (by
      intro p
      exact condition_choose (D := G i) (p := p) (by rw [hG.total]; exact le_top))
  choose A hA hpair hit using ant
  let S : Set (Word ρ θ) := ⋃ i, ⋃ q : A i, Prod.fst '' dom q.val
  have reg := isRegular_succ (hρ.trans hμ)
  have hS : #S ≤ μ := by
    apply lt_succ_iff.mp
    refine (card_iUnion_lt_iff_forall_of_isRegular reg (lt_succ_iff.mpr hI)).2 ?_
    intro i
    have hc : #(A i) ≤ μ := (lt_succ_iff.mp (cc _ (hpair i))).trans hμ
    refine (card_iUnion_lt_iff_forall_of_isRegular reg (lt_succ_iff.mpr hc)).2 ?_
    exact fun q => (mk_image_le.trans_lt q.val.small).trans_le (hμ.trans (lt_succ _).le)
  have kept (i : I) (q : Cohen ρ θ) (hq : q ∈ A i) : Retains (coords S) q :=
    fun a ha => mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨⟨q, hq⟩, ⟨a, ha, rfl⟩⟩⟩
  refine ⟨S, hS, ?_⟩
  intro i z p hp
  apply (condition_le_iff _ _).2
  apply (regularize_roSet _ _).1
  intro q hq
  obtain ⟨d, hd, s, hsq, hsd⟩ := hit i q
  obtain ⟨v, hv⟩ := hA i d hd
  have hsp : project (coords S) s ≤ project (coords S) p :=
    (project_le_iff _ _).2 (hsq.trans hq)
  obtain ⟨t, htp, hts, _⟩ := lift_refinement hρ p _ hsp
  have htd : t ≤ d := hts.trans ((project_le_iff s ⟨d, kept i d hd⟩).2 hsd)
  have hvz : v = z := by
    by_contra hne
    have he : condition t ≤ G i v ⊓ G i z :=
      le_inf ((condition_mono htd).trans hv) ((condition_mono htp).trans hp)
    rw [disjoint_iff.mp (hG.unique i v z hne)] at he
    exact roSet_bot t ((condition_le_iff _ _).1 he)
  subst v
  exact ⟨s, hsq, (condition_le_iff _ _).1 ((condition_mono hsd).trans hv)⟩

end Supports

section Gates
variable {M : Type u} {Z : Type*}

/-- The support is fixed for one entire host, uniformly over rows and bits. -/
def HostSupport (H : M → Carrier κ → Carrier ρ → PosetRO (Cohen ρ θ)) : Prop :=
  ∀ m, ∃ S : Set (Word ρ θ), #S ≤ κ ∧ ∀ k r, Supported (coords S) (H m k r)

/-- One whole probe-label map costs at most ρ extra words, regardless
of the old support. There is no cardinal bound on the space of labels. -/
def ProbeSupport (G : Carrier ρ → Z → PosetRO (Cohen ρ θ)) : Prop :=
  ∃ T : Set (Word ρ θ), #T ≤ ρ ∧ ∀ S : Set (Word ρ θ),
    ∀ r z, Supported (coords (S ∪ T)) (G r z)

/-- The chain-condition gate can be discharged by the actual domain
Δ-system calculation when the stated exponent bound is available. -/
theorem cohenCC_of_power (hρ : ρ.IsRegular) (hpow : ρ ^< ρ ≤ ρ) : CohenCC ρ θ :=
  chainCondition hρ hpow

theorem host_support_of_cc (hρ : ℵ₀ ≤ ρ) (h : Radii ρ lam κ θ)
    (cc : CohenCC ρ θ) (H : M → Carrier κ → Carrier ρ → PosetRO (Cohen ρ θ)) :
    HostSupport H := by
  intro m
  have hρκ : ρ ≤ κ := ((lt_succ ρ).le.trans h.repeats).trans h.guest
  have hI : #(Carrier κ × Carrier ρ) ≤ κ := by
    simp only [Carrier, mk_prod, lift_id, mk_ord_toType]
    exact (mul_eq_left (hρ.trans hρκ) hρκ (aleph0_pos.trans_le hρ).ne').le
  let G (i : Carrier κ × Carrier ρ) (b : Bool) :=
    if b then H m i.1 i.2 else (H m i.1 i.2)ᶜ
  have hG : LabelName G := by
    constructor
    · intro i
      apply top_unique
      calc
        ⊤ = H m i.1 i.2 ⊔ (H m i.1 i.2)ᶜ := sup_compl_eq_top.symm
        _ ≤ ⨆ b, G i b := sup_le (le_iSup (G i) true) (le_iSup (G i) false)
    · intro i b c hne
      cases b <;> cases c
      · exact (hne rfl).elim
      · exact disjoint_compl_left
      · exact disjoint_compl_right
      · exact (hne rfl).elim
  obtain ⟨S, hS, hs⟩ := support_of_cc hρ cc hρκ hI G hG
  exact ⟨S, hS, fun k r => hs (k, r) true⟩

theorem probe_support_of_cc (hρ : ℵ₀ ≤ ρ) (cc : CohenCC ρ θ)
    (G : Carrier ρ → Z → PosetRO (Cohen ρ θ)) (hG : LabelName G) :
    ProbeSupport G := by
  obtain ⟨T, hT, ht⟩ := support_of_cc hρ cc le_rfl (mk_ord_toType ρ).le G hG
  exact ⟨T, hT, fun _ r z => (ht r z).mono (preimage_mono subset_union_right)⟩

end Gates

end IU1637Cohen
