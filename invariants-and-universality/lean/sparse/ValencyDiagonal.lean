module

public import ValencyDiagonalCore

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root

/-- The printed product conclusion on any cardinal universe representation
of the actual cofinal set of scales. -/
theorem product_diagonal_on_cardinal_set (κ : Cardinal.{u}) (hSing : κ.IsSingular)
    (S : Set Cardinal.{u}) (hInf : ∀ i ∈ S, ℵ₀ ≤ i)
    (hbad : ∀ d < κ, ∃ i ∈ S, d ≤ i ∧ 1 < ordinaryHostNumber i)
    (J : Type u) (e : J ≃ S) :
    κ < Order.cof (Tuple (fun j : J => (e j).1)) := by
  apply diagonal_product (fun j : J => (e j).1) (fun j => hInf _ (e j).2)
  intro d hd
  obtain ⟨b,hb,hdb,hU⟩ := hbad (Order.succ d) (hSing.isSuccLimit.succ_lt hd)
  refine ⟨e.symm ⟨b,hb⟩,?_⟩
  exact (by simpa only [e.apply_symm_apply] using And.intro ((Order.lt_succ d).trans_le hdb) hU)

/-- If ordinary universality fails cofinally below the singular cardinal,
then even κ arbitrary hosts cannot cover all capped λ-guests by exact
valency-preserving induced embeddings. -/
theorem no_small_valency_family_of_cofinal_bad (full : FullRootCalculation.{u})
    (κ : Cardinal.{u}) (hSing : κ.IsSingular)
    (hbad : ∀ d < κ, ∃ b < κ, d < b ∧ 1 < ordinaryHostNumber b)
    (c : Cardinal.{u}) (hc : c ≤ κ) :
    ¬ ArbitraryValencyCover κ c := by
  obtain ⟨S,hInf,hBelow,hIndex,hCof,hBad⟩ := small_cofinal_bad_set κ hSing hbad
  have hCof' : ∀ d < κ, ∃ i ∈ S, d ≤ i := fun d hd =>
    let ⟨i,hi,he⟩ := hCof d hd
    ⟨i,hi,he.le⟩
  obtain ⟨J,e,hlower⟩ := valencyCover_bounds_product full κ hSing S hInf hBelow hIndex hCof'
  have hp := product_diagonal_on_cardinal_set κ hSing S hInf
    (fun d hd => let ⟨i,hi,he⟩ := hCof d hd; ⟨i,hi,he.le,hBad i hi⟩) J e
  intro hCover
  have hb := (hlower c hCover).trans hc
  rw [rootLoss,ite_eq_right (not_le_of_gt hp)] at hb
  exact (not_le_of_gt hp) hb

/-- Stronger form of the printed eventual assertion: even a family of at
most κ arbitrary hosts forces eventual ordinary single-host universality
below κ. -/
theorem eventually_ordinary_one_of_valency_cover (full : FullRootCalculation.{u})
    (κ : Cardinal.{u}) (hSing : κ.IsSingular) (c : Cardinal.{u}) (hc : c ≤ κ)
    (hCover : ArbitraryValencyCover κ c) :
    ∃ d < κ, ∀ b, d ≤ b → b < κ → ordinaryHostNumber b = 1 := by
  by_contra! h
  have hbad (d : Cardinal.{u}) (hd : d < κ) :
      ∃ b < κ, d < b ∧ 1 < ordinaryHostNumber b := by
    obtain ⟨b,hb,hbκ,hne⟩ := h (Order.succ d) (hSing.isSuccLimit.succ_lt hd)
    refine ⟨b,hbκ,(Order.lt_succ d).trans_le hb,?_⟩
    exact (one_le_ordinaryHostNumber b).lt_of_ne hne.symm
  exact no_small_valency_family_of_cofinal_bad full κ hSing hbad c hc hCover

/-- Exact single internal host phrasing of the original consequence. -/
theorem eventual_of_one_internal_host (full : FullRootCalculation.{u})
    (κ : Cardinal.{u}) (hSing : κ.IsSingular)
    (H : CappedGraph κ) (hH : ∀ G : CappedGraph κ, UnrootedValMode false G.val H.val) :
    ∃ d < κ, ∀ b, d ≤ b → b < κ → ordinaryHostNumber b = 1 := by
  have hCover : ArbitraryValencyCover κ 1 :=
    ⟨{H.val},(Cardinal.mk_singleton H.val).le,fun G => ⟨H.val,Set.mem_singleton _,hH G⟩⟩
  exact eventually_ordinary_one_of_valency_cover full κ hSing 1
    ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans hSing.aleph0_le) hCover

#print axioms product_diagonal_on_cardinal_set
#print axioms no_small_valency_family_of_cofinal_bad
#print axioms eventually_ordinary_one_of_valency_cover
#print axioms eventual_of_one_internal_host

end IU.Root
