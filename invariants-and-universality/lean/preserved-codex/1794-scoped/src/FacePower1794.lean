import ExactTransfer1631

/-! §17.9.4. Power sets in the Boolean-valued extension.
Both size inequalities use the public graph predicates on arbitrary W-names.
The bound on the algebra is supplied by exact transfer. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Power
open Cardinal IU1631 IU1632 EastonBV EastonBV.Name EastonBV.SetFormula
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ q : Cardinal.{u}}

/-- The subset whose membership at coordinate i is the Boolean value b i. -/
def bits (b : Color κ → B) : Name B :=
  .sup (Color κ) (checked B) b

theorem mem_bits (b : Color κ → B) (i : Color κ) :
    mem (checked B i) (bits b) = b i := by
  classical
  change (⨆ j, b j ⊓ beq (checked B i) (checked B j)) = _
  apply le_antisymm
  · refine iSup_le fun j => ?_
    rcases eq_or_ne i j with rfl | ne
    · exact inf_le_left
    unfold checked
    rw [check_beq, ite_eq_right (fun h => ne (ordLabel_inj _ _ _ h)), inf_bot_eq]
    exact bot_le
  · exact le_iSup_of_le i (by rw [beq_refl, inf_top_eq])

theorem bits_sub (b : Color κ → B) :
    sub (bits b) (check (ordPreset κ.ord)) = ⊤ := by
  change (⨅ i, b i ⇨ mem (check (ordLabel κ.ord i)) (check (ordPreset κ.ord))) = ⊤
  exact top_unique (le_iInf fun i => le_himp_iff.mpr
    (le_top.trans (checkedRoster_mem_at κ.ord i).ge))

theorem normalize {x : Name B} {p : B} (h : p ≤ sub x (check (ordPreset κ.ord))) :
    p ≤ beq x (bits (κ := κ) (fun i => mem (checked B i) x)) := by
  rw [check_ordPreset] at h
  exact normalize_check_subset (.mk (Color κ) (ordLabel κ.ord)) h

/-- All names for subsets of the checked ordinal, including new subsets. -/
def name (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) : Name B :=
  namedFamilyValues (bits (B := B) (κ := κ))

theorem mem_name (x : Name B) (κ : Cardinal.{u}) :
    mem x (name B κ) = sub x (check (ordPreset κ.ord)) := by
  unfold name
  rw [range_mem]
  apply le_antisymm
  · refine iSup_le fun b => ?_
    rw [beq_iff]
    refine le_iInf fun i => le_himp_iff.mpr ?_
    have h := sub_apply (x := x) (y := bits b) le_rfl i
    have h' := mem_congr_set (z := x.item i) (bits_sub b).ge
    rw [top_inf_eq] at h'
    exact (inf_le_inf_right _ inf_le_left).trans (h.trans h')
  · exact le_iSup_of_le _ (normalize le_rfl)

/-- Truth of a functional graph from J covering A. Surjectivity allows
the graph to be partial on unused keys, as in cardinalCollapseTruth. -/
def onto (A J : Name B) : B :=
  ⨆ G, bankFunctionTruth A J G ⊓ bankCoverageTruth A J G

/-- The upper bound is witnessed by an actual graph. The lower bound
excludes every smaller ordinal name on every nonzero Boolean piece. -/
structure Exact (B : Type u) [CompleteBooleanAlgebra B] (κ q : Cardinal.{u}) : Prop where
  preserved : (cardinalCollapseTruth q : B) = ⊥
  upper : Raw.smallValue (name B κ) q = ⊤
  lower : allNameSome (check (ordPreset q.ord)) (onto (name B κ)) = ⊥

theorem Exact.no_shorter (h : Exact B κ q) (J : Name B) :
    mem J (check (ordPreset q.ord)) ⊓ onto (name B κ) J = ⊥ :=
  bot_unique ((le_iSup (fun K => mem K (check (ordPreset q.ord)) ⊓ onto (name B κ) K) J).trans
    h.lower.le)

theorem Exact.no_small (h : Exact B κ q) {μ : Cardinal.{u}} (hm : μ < q) :
    Raw.smallValue (name B κ) μ = ⊥ := by
  have hn := h.no_shorter (check (ordPreset μ.ord))
  have hm' : mem (check (ordPreset μ.ord) : Name B) (check (ordPreset q.ord)) = ⊤ := by
    rw [check_mem_exact, ite_eq_left (ordPreset_mem_of_lt (ord_lt_ord.mpr hm))]
  rw [hm',top_inf_eq] at hn
  exact bot_unique (inf_le_right.trans hn.le)

theorem upper_of_count (hq : ℵ₀ ≤ q) (hc : #(Color κ → B) ≤ q) :
    Raw.smallValue (name B κ) q = ⊤ := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (hc.trans_eq (mk_ord_toType q).symm)
  let f := Function.invFun e
  let a (i : Color q) := bits (κ := κ) (f i)
  have h (x : Name B) : mem x (name B κ) = mem x (namedFamilyValues a) := by
    unfold name
    rw [range_mem, range_mem]
    refine le_antisymm (iSup_le fun b => le_iSup_of_le (e b) ?_) (iSup_le fun i =>
      le_iSup_of_le (f i) le_rfl)
    rw [show a (e b) = bits b from congrArg bits (Function.leftInverse_invFun e.injective b)]
  have r := range_small a (zeroColor hq)
  unfold Raw.smallValue bankFunctionTruth bankCoverageTruth
  simp only [h]
  exact r

/-- Restriction of a covering graph to a given family f in its codomain,
followed by replacing f j by the checked ordinal j. -/
def pull (J G : Name B) (f : Color q → Name B) : Name B :=
  .sup (J.idx × Color q) (fun t => pair (J.item t.1) (checked B t.2))
    (fun t => J.weight t.1 ⊓ mem (pair (J.item t.1) (f t.2)) G)

theorem pull_read (J G : Name B) (f : Color q → Name B) (i a : Name B) :
    mem (pair i a) (pull J G f) =
      mem i J ⊓ ⨆ j, mem (pair i (f j)) G ⊓ beq a (checked B j) := by
  change (⨆ t : J.idx × Color q, (J.weight t.1 ⊓ mem (pair (J.item t.1) (f t.2)) G) ⊓
    beq (pair i a) (pair (J.item t.1) (checked B t.2))) = _
  simp only [canonicalPair_beq_eq]
  apply le_antisymm
  · refine iSup_le fun ⟨k,j⟩ => le_inf (le_iSup_of_le k
      (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)))
      (le_iSup_of_le j (le_inf ?_ (inf_le_right.trans inf_le_right)))
    exact (le_inf (inf_le_right.trans (inf_le_left.trans_eq (beq_symm _ _)))
      (inf_le_left.trans inf_le_right)).trans (predicate_graph _ _ _ _)
  · unfold mem
    rw [iSup_inf_eq]
    refine iSup_le fun k => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun j => le_iSup_of_le (k,j) (le_inf
      (le_inf (inf_le_left.trans inf_le_left) ?_)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))
    exact (le_inf (inf_le_left.trans inf_le_right)
      (inf_le_right.trans inf_le_left)).trans (predicate_graph _ _ _ _)

private theorem single {A J G i a b : Name B} {p : B}
    (h : p ≤ bankFunctionTruth A J G) (hi : p ≤ mem i J)
    (ha : mem a A = ⊤) (hb : mem b A = ⊤)
    (ga : p ≤ mem (pair i a) G) (gb : p ≤ mem (pair i b) G) : p ≤ beq a b := by
  have h₁ := (le_inf le_rfl hi).trans (le_himp_iff.mp (h.trans (iInf_le _ i)))
  have h₂ := h₁.trans (iInf_le _ a)
  rw [ha, top_himp] at h₂
  have h₃ := h₂.trans (iInf_le _ b)
  rw [hb, top_himp] at h₃
  exact (le_inf le_rfl (le_inf ga gb)).trans (le_himp_iff.mp h₃)

private theorem pull_single {A J G i a b : Name B} {p : B}
    {f : Color q → Name B} (hf : ∀ j, mem (f j) A = ⊤)
    (hd : ∀ j k, j ≠ k → beq (f j) (f k) = ⊥)
    (h : p ≤ bankFunctionTruth A J G)
    (ha : p ≤ mem (pair i a) (pull J G f)) (hb : p ≤ mem (pair i b) (pull J G f)) :
    p ≤ beq a b := by
  rw [pull_read] at ha hb
  have hi : p ≤ mem i J := ha.trans inf_le_left
  apply (le_inf (le_inf le_rfl (ha.trans inf_le_right)) (hb.trans inf_le_right)).trans
  rw [inf_iSup_eq p, iSup_inf_eq]
  refine iSup_le fun j => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun k => ?_
  rcases eq_or_ne j k with rfl | ne
  · exact (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
      (inf_le_right.trans (inf_le_right.trans_eq (beq_symm _ _)))).trans (beq_trans _ _ _)
  · apply le_trans _ ((hd j k ne).le.trans bot_le)
    exact single (inf_le_left.trans (inf_le_left.trans h))
      (inf_le_left.trans (inf_le_left.trans hi)) (hf j) (hf k)
      (inf_le_left.trans (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_left)

/-- Pulling a graph back along pairwise forced-distinct members of A
preserves functionality and coverage. The domain J can be any name. -/
theorem onto_restrict {A : Name B} (J : Name B)
    (f : Color q → Name B) (hf : ∀ j, mem (f j) A = ⊤)
    (hd : ∀ j k, j ≠ k → beq (f j) (f k) = ⊥) :
    onto A J ≤ onto (check (ordPreset q.ord)) J := by
  refine iSup_le fun G => le_iSup_of_le (pull J G f) (le_inf ?_ ?_)
  · refine le_iInf fun i => le_himp_iff.mpr (le_iInf fun a =>
      le_himp_iff.mpr (le_iInf fun b => le_himp_iff.mpr (le_himp_iff.mpr ?_)))
    exact pull_single hf hd
      (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))))
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
  · refine le_iInf fun a => le_himp_iff.mpr ?_
    rw [checkedRoster_mem, inf_iSup_eq]
    refine iSup_le fun j => ?_
    have hc := iInf_le (fun x => mem x A ⇨
      ⨆ i, mem i J ⊓ mem (pair i x) G) (f j)
    rw [hf j,top_himp] at hc
    apply (inf_le_inf_right _ (inf_le_right.trans hc)).trans
    rw [iSup_inf_eq]
    refine iSup_le fun i => le_iSup_of_le i ?_
    rw [pull_read]
    exact le_inf (inf_le_left.trans inf_le_left) (le_inf (inf_le_left.trans inf_le_left)
      (le_iSup_of_le j (le_inf (inf_le_left.trans inf_le_right) inf_le_right)))

theorem exact_of_codes (hq : ℵ₀ ≤ q) (hp : (cardinalCollapseTruth q : B) = ⊥)
    (hc : #(Color κ → B) ≤ q) (f : Color q → Name B)
    (hf : ∀ j, sub (f j) (check (ordPreset κ.ord)) = ⊤)
    (hd : ∀ j k, j ≠ k → beq (f j) (f k) = ⊥) : Exact B κ q where
  preserved := hp
  upper := upper_of_count hq hc
  lower := bot_unique (le_trans (b := cardinalCollapseTruth q) (iSup_mono fun J =>
    inf_le_inf_left _ (onto_restrict J f (fun j => (mem_name _ _).trans (hf j)) hd)) hp.le)

/-- The ground subsets provide pairwise forced-distinct members. -/
def old (B : Type u) [CompleteBooleanAlgebra B] (s : Set (Color κ)) : Name B := by
  classical
  exact bits (κ := κ) (fun i => if i ∈ s then (⊤ : B) else ⊥)

theorem old_distinct (B : Type u) [CompleteBooleanAlgebra B]
    (s t : Set (Color κ)) (hne : s ≠ t) : beq (old B s) (old B t) = ⊥ := by
  classical
  have aux (u v : Set (Color κ)) (h : ¬ beq (old B u) (old B v) ≤ ⊥) : u ⊆ v := by
    intro i hi
    by_contra hn
    apply h
    have hs : beq (old B u) (old B v) ≤ sub (old B u) (old B v) := by
      rw [beq_iff]
      exact inf_le_left
    have he := mem_congr_set (z := checked B i) hs
    unfold old at he
    rw [mem_bits,mem_bits,ite_eq_left hi,ite_eq_right hn,inf_top_eq] at he
    exact he
  apply bot_unique
  by_contra h
  exact hne (Set.Subset.antisymm (aux s t h) (aux t s (by rwa [beq_symm])))

/-- The ground 2^κ is still a cardinal and is exactly the size of the
extension power set of κ under the hypotheses of exact transfer. -/
theorem «exact» (hκ : ℵ₀ ≤ κ) (h : IU1631.Result B κ) : Exact B κ (2 ^ κ) := by
  have hl : κ ≤ 2 ^ κ := (Cardinal.cantor κ).le
  have hsize : #(Color κ → B) ≤ 2 ^ κ := by
    rw [mk_arrow, lift_id, lift_id, mk_ord_toType]
    exact (power_le_power_right h.size).trans_eq (power_self_eq hκ)
  have he : #(Color (2 ^ κ)) = #(Set (Color κ)) := by
    rw [mk_set, mk_ord_toType, mk_ord_toType]
  obtain ⟨e⟩ := Cardinal.eq.mp he
  refine exact_of_codes (hκ.trans hl) (h.cardinals _ hl) hsize
    (fun j => old B (e j)) ?_ (fun j k hne => old_distinct B _ _ (e.injective.ne hne))
  intro j
  unfold old
  exact bits_sub _

end IU1794.Power
end

#print axioms IU1794.Power.mem_name
#print axioms IU1794.Power.Exact.no_small
#print axioms IU1794.Power.onto_restrict
#print axioms IU1794.Power.exact_of_codes
#print axioms IU1794.Power.exact
