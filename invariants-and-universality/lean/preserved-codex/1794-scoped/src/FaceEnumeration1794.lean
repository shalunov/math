import FaceEnumDefs1794
import FacePower1794

/-! §17.9.4. A Boolean enumeration without repetitions.
At step i take the i-th entry of the given covering list wherever it
has not appeared before. On the remaining pieces use any unused value.
A shortage on a nonzero piece would give a shorter covering graph there. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Power
open Cardinal IU1631 IU1632 EastonBV EastonBV.Name EastonBV.SetFormula
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ q : Cardinal.{u}}

/-- If an initial segment already covers A on p, the graph with the
original ordinal keys witnesses that fact at the internal level. -/
private theorem early {i : Color q} (g : Set.Iio i → Name B) (A : Name B) (p : B)
    (h : ∀ x, p ⊓ mem x A ≤ mem x (namedFamilyValues g)) :
    p ≤ onto A (checked B i) := by
  let L (j : Set.Iio i) := ordLabel q.ord j.val
  let G := namedFamilyGraph L g
  have hg (j : Set.Iio i) (x : Name B) :
      mem (pair (check (L j)) x) G = beq x (g j) :=
    namedFamilyGraph_read L g (fun _ _ e => Subtype.ext (ordLabel_inj q.ord _ _ e)) j x
  have hu (k a b : Name B) : mem (pair k a) G ⊓ mem (pair k b) G ≤ beq a b := by
    change (⨆ j, (⊤ : B) ⊓ beq (pair k a) (pair (check (L j)) (g j))) ⊓
      mem (pair k b) G ≤ _
    simp only [top_inf_eq, canonicalPair_beq_eq]
    rw [iSup_inf_eq]
    refine iSup_le fun j => ?_
    have hb := (predicate_graph G b k (check (L j))).trans_eq ((hg j b).trans (beq_symm _ _))
    exact (le_inf (inf_le_left.trans inf_le_right)
      ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans hb)).trans (beq_trans _ _ _)
  refine le_iSup_of_le G (le_inf ?_ ?_)
  · exact le_iInf fun k => le_himp_iff.mpr (le_iInf fun a =>
      le_himp_iff.mpr (le_iInf fun b => le_himp_iff.mpr
        (le_himp_iff.mpr (inf_le_right.trans (hu k a b)))))
  · refine le_iInf fun a => le_himp_iff.mpr ((h a).trans ?_)
    rw [range_mem]
    refine iSup_le fun j => le_iSup_of_le (check (L j)) (le_inf ?_ (hg j a).ge)
    unfold L checked
    rw [check_ordLabel_mem_exact, ite_eq_left (show j.val < i from j.property)]
    exact le_top

/-- Score 1 requests an unused member of A, giving priority to v. -/
private def score (A U v x : Name B) : B :=
  (mem x A ⊓ (mem x U)ᶜ) ⊓ (mem v U ⊔ beq x v)

private theorem score_congr (A U v : Name B) :
    ∀ x y, beq x y ⊓ score A U v x ≤ score A U v y := by
  unfold score
  refine predicate_inf (predicate_inf (fun x y => mem_congr_item x y A)
    (predicate_compl (fun x y => mem_congr_item x y U))) ?_
  intro x y
  rw [inf_sup_left]
  refine sup_le (inf_le_right.trans le_sup_left) (le_sup_of_le_right ?_)
  rw [beq_symm x y]
  exact beq_trans _ _ _

private theorem choose_entry (h : Exact B κ q) (i : Color q) (g : Set.Iio i → Name B)
    (v : Name B) (hv : mem v (name B κ) = ⊤) :
    ∃ y, score (name B κ) (namedFamilyValues g) v y = ⊤ := by
  let A := name B κ
  let U := namedFamilyValues g
  let d := (⨆ x, score A U v x)ᶜ
  obtain ⟨y,hy⟩ := Raw.maximum (score A U v) (score_congr A U v)
  refine ⟨y, hy.trans (compl_eq_bot.mp ?_)⟩
  have hd : d ≤ mem v U := by
    apply compl_le_iff_compl_le.mpr
    refine le_iSup_of_le v ?_
    unfold score A
    rw [hv, beq_refl, sup_top_eq, inf_top_eq, top_inf_eq]
  have hc (x : Name B) : d ⊓ mem x A ≤ mem x U := by
    rw [← compl_compl (mem x U)]
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have hs : d ⊓ mem x A ⊓ (mem x U)ᶜ ≤ ⨆ z, score A U v z :=
      le_iSup_of_le x (le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
        (inf_le_left.trans (inf_le_left.trans (hd.trans le_sup_left))))
    exact (le_inf hs (show d ⊓ mem x A ⊓ (mem x U)ᶜ ≤ d from
      inf_le_left.trans inf_le_left)).trans_eq inf_compl_eq_bot
  exact bot_unique ((le_inf (le_top.trans (checkedRoster_mem_at q.ord i).ge)
    (early g A d hc)).trans (h.no_shorter (checked B i)).le)

/-- Turn the public cardinality witnesses into a genuine internal
bijection. In particular, an equality 𝔠 = q yields a numbering of
all reals, even those without a ground representative. -/
theorem Exact.enumeration (h : Exact B κ q) : Nonempty (Enumeration B κ q) := by
  by_cases ht : (⊥ : B) = ⊤
  · have he (x y : B) : x = y := le_antisymm (le_top.trans (ht.ge.trans bot_le))
      (le_top.trans (ht.ge.trans bot_le))
    exact ⟨⟨fun _ => empty, fun _ => he _ _, fun _ _ _ => he _ _, fun _ => (he _ _).le⟩⟩
  obtain ⟨e,he,hc⟩ := Raw.enumerate (lt_of_le_of_ne bot_le ht) h.upper.ge
  have hm (i : Color q) := top_unique (he i)
  let step (i : Color q) (r : ∀ j : Color q, j < i → Name B) : Name B :=
    (choose_entry h i (fun j => r j.val j.property) (e i) (hm i)).choose
  let a : Color q → Name B := wellFounded_lt.fix step
  let U (i : Color q) := namedFamilyValues (fun j : Set.Iio i => a j.val)
  have ha (i : Color q) : (⊤ : B) ≤ score (name B κ) (U i) (e i) (a i) := by
    have eq : a i = step i (fun j _ => a j) := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (choose_entry h i (fun j => a j.val) (e i) (hm i)).choose_spec.ge
  have hd (i j : Color q) (hij : j < i) : beq (a i) (a j) = ⊥ := by
    have hU := (ha i).trans (inf_le_left.trans inf_le_right)
    have hz : mem (a i) (U i) = ⊥ := compl_eq_top.mp (top_unique hU)
    apply bot_unique
    apply le_trans _ hz.le
    unfold U
    rw [range_mem]
    exact le_iSup_of_le (⟨j,hij⟩ : Set.Iio i) le_rfl
  refine ⟨⟨a, fun i => ?_, fun i j ne => ?_, fun x => ?_⟩⟩
  · rw [← mem_name]
    exact top_unique ((ha i).trans (inf_le_left.trans inf_le_left))
  · rcases lt_or_gt_of_ne ne with hlt | hgt
    · exact (beq_symm _ _).trans (hd j i hlt)
    · exact hd i j hgt
  · have hcov := hc x
    rw [top_inf_eq, mem_name] at hcov
    refine hcov.trans (iSup_le fun i => ?_)
    have hseen : (⊤ : B) ≤ mem (e i) (U i) ⊔ beq (a i) (e i) :=
      (ha i).trans inf_le_right
    apply (le_inf le_rfl (le_top.trans hseen)).trans
    unfold U
    rw [inf_sup_left, range_mem, inf_iSup_eq]
    refine sup_le (iSup_le fun j => le_iSup_of_le j.val (beq_trans _ _ _))
      (le_iSup_of_le i ?_)
    rw [beq_symm (a i)]
    exact beq_trans _ _ _

theorem enumeration_of_codes (hq : ℵ₀ ≤ q) (hp : (cardinalCollapseTruth q : B) = ⊥)
    (hc : #(Color κ → B) ≤ q) (f : Color q → Name B)
    (hf : ∀ j, sub (f j) (check (ordPreset κ.ord)) = ⊤)
    (hd : ∀ j k, j ≠ k → beq (f j) (f k) = ⊥) :
    Nonempty (Enumeration B κ q) :=
  (exact_of_codes hq hp hc f hf hd).enumeration

end IU1794.Power
end

#print axioms IU1794.Power.Exact.enumeration
#print axioms IU1794.Power.enumeration_of_codes
