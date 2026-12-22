module

public import SmallCoverMenus

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root

private theorem one_le_of_cover {X Y : Type u} [Nonempty X] {R : X → Y → Prop}
    {q : Cardinal.{u}} (h : CofinalAt R q) : 1 ≤ q := by
  obtain ⟨F,hF,hAll⟩ := h
  obtain ⟨y,hy,_⟩ := hAll (Classical.choice ‹Nonempty X›)
  exact (Cardinal.mk_ne_zero_iff.mpr ⟨⟨y,hy⟩⟩ |> Cardinal.one_le_iff_ne_zero.mpr).trans hF

/-- Both menu and global cover budgets are exactly one when the complete
universe fits, or when the union budget admits only the empty request. -/
theorem small_menu_cover_iff_global_trivial (X I : Type u) (b : I → Cardinal.{u})
    (ρ κ q : Cardinal.{u}) (h : ρ = 0 ∨ (Cardinal.mk X ≤ κ ∧ ∀ i, Cardinal.mk X ≤ b i)) :
    SmallMenuCover X I b ρ q ↔ GlobalSubsetCover X ρ κ q := by
  classical
  let E : SmallMenu X I b := fun _ => ⟨∅,by simp⟩
  have hE : E.Union = ∅ := by
    change (⋃ _ : I, (∅ : Set X)) = ∅
    simp
  let _ : Nonempty {S : SmallMenu X I b // Cardinal.mk S.Union ≤ ρ} := ⟨⟨E,by rw [hE]; simp⟩⟩
  let _ : Nonempty (SmallSubset X ρ) := ⟨⟨∅,by simp⟩⟩
  suffices (SmallMenuCover X I b ρ q ↔ 1 ≤ q) ∧ (GlobalSubsetCover X ρ κ q ↔ 1 ≤ q) from
    this.1.trans this.2.symm
  rcases h with rfl | ⟨hκ,hb⟩
  · refine ⟨⟨one_le_of_cover,fun hq => ?_⟩,⟨one_le_of_cover,fun hq => ?_⟩⟩
    · refine ⟨{E},(Cardinal.mk_singleton E).trans_le hq,fun s => ⟨E,Set.mem_singleton _,?_⟩⟩
      intro i x hx
      have hs : s.val.Union = ∅ := Cardinal.mk_set_eq_zero_iff.mp (le_antisymm s.property (bot_le : (⊥ : Cardinal.{u}) ≤ _))
      have : x ∈ s.val.Union := Set.mem_iUnion.mpr ⟨i,hx⟩
      rw [hs] at this
      exact (Set.notMem_empty x this).elim
    · let e : SmallSubset X κ := ⟨∅,by simp⟩
      refine ⟨{e},(Cardinal.mk_singleton e).trans_le hq,fun s => ⟨e,Set.mem_singleton _,?_⟩⟩
      have hs : s.val = ∅ := Cardinal.mk_set_eq_zero_iff.mp (le_antisymm s.property (bot_le : (⊥ : Cardinal.{u}) ≤ _))
      change s.val ⊆ e.val
      rw [hs]
  · refine ⟨⟨one_le_of_cover,fun hq => ?_⟩,⟨one_le_of_cover,fun hq => ?_⟩⟩
    · let U : SmallMenu X I b := fun i => ⟨Set.univ,Cardinal.mk_univ.trans_le (hb i)⟩
      exact ⟨{U},(Cardinal.mk_singleton U).trans_le hq,fun _ => ⟨U,Set.mem_singleton _,fun _ => Set.subset_univ _⟩⟩
    · let U : SmallSubset X κ := ⟨Set.univ,Cardinal.mk_univ.trans_le hκ⟩
      exact ⟨{U},(Cardinal.mk_singleton U).trans_le hq,fun _ => ⟨U,Set.mem_singleton _,Set.subset_univ _⟩⟩

/-- Finite successors from an infinite θ, their κ=θ^(+ω) supremum, and König's
strict exclusion of equal 2^θ and κ. -/
theorem two_power_ne_finite_successor_sup (θ κ : Cardinal.{u}) (hθ : ℵ₀ ≤ θ)
    (hSup : (⨆ i : ULift.{u} ℕ, Order.succ^[i.down] θ) = κ) :
    (2 : Cardinal.{u}) ^ θ ≠ κ := by
  intro h
  have hc : θ < κ.ord.cof := by rw [← h]; exact Cardinal.lt_cof_ord_power hθ (by simp)
  have hI : Cardinal.mk (ULift.{u} ℕ) < κ.ord.cof := by
    simpa using hθ.trans_lt hc
  have hm (i : ULift.{u} ℕ) : Order.succ^[i.down] θ < κ := by
    rw [← hSup]
    calc
      Order.succ^[i.down] θ < Order.succ (Order.succ^[i.down] θ) := Order.lt_succ _
      _ = Order.succ^[(i.down + 1)] θ := (Function.iterate_succ_apply' _ _ _).symm
      _ ≤ ⨆ i : ULift.{u} ℕ, Order.succ^[i.down] θ :=
        le_ciSup Cardinal.bddAbove_of_small (ULift.up (i.down+1))
  exact (not_lt_of_ge hSup.ge) (Cardinal.iSup_lt_of_lt_cof_ord hI hm)

theorem two_power_countable_power (θ : Cardinal.{u}) (hθ : ℵ₀ ≤ θ) :
    ((2 : Cardinal.{u}) ^ θ) ^ ℵ₀ = (2 : Cardinal.{u}) ^ θ := by
  rw [← Cardinal.power_mul,Cardinal.mul_aleph0_eq hθ]

/-- The full literal bounded-union budget equality of uni:val:reals.
The cofinal tail is presented by its indices; it must start above 2^θ
only in the small-continuum case. The request budgets include zero and
all positive cardinals at most κ. -/
theorem finite_successor_reals_menu_equality
    (θ κ ρ q : Cardinal.{u}) (X I : Type u) (b : I → Cardinal.{u})
    (hθ : ℵ₀ ≤ θ) (hX : Cardinal.mk X = (2 : Cardinal.{u}) ^ θ)
    (hρ : ρ ≤ κ) (hIq : Cardinal.mk I ≤ ℵ₀)
    (hbmin : ∀ i, θ ≤ b i) (hb : ∀ i, b i ≤ κ)
    (hSup : (⨆ i : ULift.{u} ℕ, Order.succ^[i.down] θ) = κ)
    (hTail : (⨆ i, b i) = κ)
    (hLate : (2 : Cardinal.{u}) ^ θ < κ → ∀ i, (2 : Cardinal.{u}) ^ θ ≤ b i) :
    SmallMenuCover X I b ρ q ↔ GlobalSubsetCover X ρ κ q := by
  by_cases h0 : ρ = 0
  · exact small_menu_cover_iff_global_trivial X I b ρ κ q (Or.inl h0)
  · rcases (ne_iff_lt_or_gt.mp (two_power_ne_finite_successor_sup θ κ hθ hSup)) with hl | hi
    · exact small_menu_cover_iff_global_trivial X I b ρ κ q
        (Or.inr ⟨hX.trans_le hl.le,fun i => hX.trans_le (hLate hl i)⟩)
    · exact finite_successor_menu_cover_iff θ κ ρ ((2 : Cardinal.{u}) ^ θ) q X I b
        hθ hX hi (Cardinal.one_le_iff_ne_zero.mpr h0) hρ hIq hbmin hb
        (two_power_countable_power θ hθ) hSup hTail

/-- On the big-continuum branch the initial description pool b^θ has
exactly 2^θ elements at every b between θ and κ. -/
theorem finite_successor_large_description_pool (θ b κ : Cardinal.{u}) (hθ : ℵ₀ ≤ θ)
    (hb : θ ≤ b) (hbκ : b ≤ κ) (hK : κ < (2 : Cardinal.{u}) ^ θ) :
    b ^ θ = (2 : Cardinal.{u}) ^ θ := by
  have h2 : (2 : Cardinal.{u}) ≤ b := (by simp : (2 : Cardinal.{u}) ≤ ℵ₀).trans (hθ.trans hb)
  apply le_antisymm _ (Cardinal.power_le_power_right h2)
  calc
    b ^ θ ≤ ((2 : Cardinal.{u}) ^ θ) ^ θ := Cardinal.power_le_power_right (hbκ.trans hK.le)
    _ = (2 : Cardinal.{u}) ^ θ := by rw [← Cardinal.power_mul,Cardinal.mul_eq_self hθ]

#print axioms two_power_ne_finite_successor_sup
#print axioms finite_successor_reals_menu_equality
#print axioms finite_successor_large_description_pool

end IU.Root

