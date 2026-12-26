import GroupMinima1639

/-! §16.3.9. Three different contexts:
* the locked preparation from GCH (StageGraphs1639.locked),
* the named comparison over the Cohen step from intermediate data,
* attained ordinary minima from the arithmetic of the realized universe.
No identification of different Boolean universes is made here. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open EastonBV EastonBV.Name IU1638
namespace IU1639.NamedGroup
universe u

/-- Price in a two-valued realization, read entirely by testing
graphs on the given roster. -/
def price (κ : Cardinal.{u}) (R : ℕ → Prop) : Cardinal.{u} := by
  classical
  exact if nonabelian κ R then (if failsTwo κ R then ℵ_ 4 else ℵ_ 3) else 1

theorem price_eq {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) (R : ℕ → Prop) :
    price κ R = value.{u} (equations R) := by
  classical
  unfold price value
  by_cases ha : AbelianLaw.{u} (equations R)
  · rw [ite_eq_right (fun h => (read_nonabelian hk R).mp h ha),ite_eq_left ha]
  rw [ite_eq_left ((read_nonabelian hk R).mpr ha),ite_eq_right ha]
  by_cases ht : GroupLaw.{u} (equations R)
  · rw [ite_eq_right (fun h => (read_failure hk R).mp h ht),ite_eq_left ht]
  rw [ite_eq_left ((read_failure hk R).mpr ht),ite_eq_right ht]

theorem in_realization (hc : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 3)
    (hp : (2 : Cardinal.{u}) ^ ℵ₁ = ℵ_ 4)
    (hq : (2 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4)
    (L : IntervalLadderSystem (ℵ_ 2 : Cardinal.{u}) ℵ₁)
    (hu : ArrayNumber 2 (ℵ_ 2) (ℵ_ 2) Bitslot.{u} = ℵ_ 3) :
    (ℵ_ 2 : Cardinal.{u}) < 2 ^ ℵ₀ ∧
    (∀ R : ℕ → Prop, Exact (ℵ_ 2 : Cardinal.{u}) R (price (ℵ_ 2) R)) ∧
    ∀ E : Equations, price (ℵ_ 2 : Cardinal.{u}) (encode E) = value E ∧
      ∀ t : Bool, IsLeast {r : Cardinal.{u} | Family t ⊤ (ℵ_ 2) (encode E) r} (value E) ∧
        number t ⊤ (ℵ_ 2 : Cardinal.{u}) (encode E) = value E ∧
        joint t (ℵ_ 2 : Cardinal.{u}) E = value E := by
  obtain ⟨hb,hr⟩ := ordinary_rows hc hp hq L hu
  refine ⟨hb,fun R => ?_,fun E => ?_⟩
  · rw [price_eq second_regular.1]
    exact (hr R).1
  · rw [price_eq second_regular.1 (encode E),equations_encode]
    have hh := (hr (encode E)).1.2
    rw [equations_encode] at hh
    exact ⟨rfl,hh⟩

/-- A budget lower obstruction is on the whole nonzero overlap, even
if only some part of it sees a witness. The first and last prices are attained. -/
def Comparisons (κ θ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : Prop :=
  ∀ (p : B) (V : Name B),
    Family true p κ (readLaws V) θ ∧
    (∀ t q, Family t p κ (readLaws V) q →
      (⊥ < p → 1 ≤ q) ∧ (⊥ < p ⊓ nonabelian κ (readLaws V) → Order.succ κ ≤ q)) ∧
    (⊥ < p → p ⊓ nonabelian κ (readLaws V) = ⊥ → ∀ t : Bool,
      IsLeast {q | Family t p κ (readLaws V) q} 1 ∧ number t p κ (readLaws V) = 1) ∧
    (⊥ < p ⊓ failsTwo κ (readLaws V) → ∀ t : Bool,
      IsLeast {q | Family t p κ (readLaws V) q} θ ∧ number t p κ (readLaws V) = θ)

theorem Comparisons.sets {κ θ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
    (h : Comparisons κ θ B) (hk : ℵ₀ ≤ κ) (hc : (cardinalCollapseTruth θ : B) = ⊥) :
    SetComparisons κ θ B := by
  intro V t
  refine ⟨top_unique ((Wfamily_iff hk).mpr ?_), Wleast_of_local hk (IU1631.one_preserved B)
    (fun p hp he => ?_), Wlower_of_local (fun p hp he q hf => ?_),
    Wleast_of_local hk hc (fun p hp he => ?_)⟩
  · obtain ⟨J,L,hJ,hg,hi,hcov⟩ := (h ⊤ V).1
    exact ⟨J,L,hJ,hg,fun _ => hi rfl,hcov⟩
  · exact ((h p V).2.2.1 hp (disjoint_iff.mp (le_compl_iff_disjoint_right.mp he)) t).1
  · exact ((h p V).2.1 t q hf).2 (hp.trans_le (le_inf le_rfl he))
  · exact ((h p V).2.2.2 (hp.trans_le (le_inf le_rfl he)) t).1

theorem cohen_comparisons (ch : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁)
    (hp : (2 : Cardinal.{u}) ^ ℵ₁ = ℵ_ 4)
    (hq : (2 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4)
    (G : GraphCode (ℵ_ 2 : Cardinal.{u}))
    (hg : ∀ X : GraphCode (ℵ_ 2 : Cardinal.{u}), Nonempty (X.graph ↪g G.graph))
    (L : IntervalLadderSystem (ℵ_ 2 : Cardinal.{u}) ℵ₁) :
    let B := AddRO (ℵ_ 3 : Cardinal.{u})
    Nontrivial B ∧
    (∀ c : Cardinal.{u}, ℵ₀ ≤ c → (cardinalCollapseTruth c : B) = ⊥) ∧
    ExactPower B NatKey.{u} (ℵ_ 3) ∧ ExactPower B (Slot (ℵ₁ : Cardinal.{u})) (ℵ_ 4) ∧
    ExactPower B (Slot (ℵ_ 2 : Cardinal.{u})) (ℵ_ 4) ∧
    (∀ A : Name B, ∃ i, clubTruth (coeff (IntervalOrdinal (ℵ_ 2)) A) ≤
      ⨅ x, coeff (IntervalOrdinal (ℵ_ 2)) A (L.ladder i x)) ∧
    WleastTruth B 2 (ℵ_ 2) (ℵ_ 2) 2 (ℵ_ 3) = ⊤ ∧
    (∀ p : B, ⊥ < p → WU p 2 (ℵ_ 2) (ℵ_ 2) 2 = ℵ_ 3 ∧
      ∀ τ, p ≤ WfamilyTruth B 2 (ℵ_ 2) (ℵ_ 2) 2 τ ↔ ℵ_ 3 ≤ τ) ∧
    Comparisons (ℵ_ 2) (ℵ_ 4) B ∧ SetComparisons (ℵ_ 2) (ℵ_ 4) B := by
  obtain ⟨nt,preserve,r,p₁,p₂,g,ws,_,w⟩ := cohen_step ch hp hq G hg L
  refine ⟨nt,preserve,r,p₁,p₂,g,ws,w,?_⟩
  have h := prepared ch G hg
  have ht : Comparisons (ℵ_ 2 : Cardinal.{u}) (ℵ_ 4) (AddFull (ℵ_ 2 : Cardinal.{u})) := by
    have upper : ∀ (s : AddFull (ℵ_ 2 : Cardinal.{u})) (V : ℕ → AddFull (ℵ_ 2 : Cardinal.{u})),
        Family true s (ℵ_ 2 : Cardinal.{u}) V (ℵ_ 4) := by
      unfold AddFull
      rw [succ_two]
      exact cohen_upper ch hp hq
    refine fun p V => ⟨upper _ _,fun t q hf => ⟨fun hpos => pos_budget second_regular.1 hpos hf,
      fun hn => named_middle_lower (aleph0_lt_aleph_one.trans first_lt_second) h hn hf⟩,
      fun hpos ha t => exact_first second_regular.1 hpos ha t,
      fun hn t => exact_last ch hp hq h L hn t⟩
  unfold AddFull at ht
  rw [succ_two] at ht
  exact ⟨ht,ht.sets second_regular.1 (preserve _ (second_regular.1.trans second_lt_fourth.le))⟩

end IU1639.NamedGroup
