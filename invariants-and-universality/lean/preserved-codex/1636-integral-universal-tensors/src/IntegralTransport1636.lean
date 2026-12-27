import IU1636Integral

/-! Obstructions to replacing the external realization by operations
in the ambient Lean universe. These statements concern the original
forcing and ground. They are not negations of relative consistency. -/
noncomputable section
namespace IU.Model1636.Integral
open Steps Cardinal EastonGround IU1631 IU1632 IU1633 RealCount IU1645 DeltaCount EastonBV
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A]

/-- Even requiring only forced inequality to survive is impossible for
a map into any ground space of at most continuum many points. No
assumption about a map on checked constants is necessary. -/
theorem collision (gch : GroundGCH) {X : Type} (hs : #X ≤ Cardinal.continuum)
    {r : V → RealName A} (hb : Bijection r) (read : RealName A → X) :
    ∃ i j : V, i ≠ j ∧ coincide (r i) (r j) = ⊥ ∧ read (r i) = read (r j) := by
  by_contra hn
  have hi : Function.Injective (read ∘ r) := by
    intro i j he
    by_contra hij
    exact hn ⟨i,j,hij,hb.1 i j hij _ (below.mp le_rfl),he⟩
  exact nu_lt_lam.not_ge (vsize.ge.trans ((mk_le_of_injective hi).trans
    (hs.trans_eq (ground_continuum gch))))

variable {P : Type} [Preorder P] (F : Table P) (e : Roster)
local notation "D" => PosetRO (Pair F e)

/-- Every ultrafilter misses a countable maximal partition, even on
this very product. Thus its quotient admits a natural-number name
different from every standard numeral. -/
theorem nonstandard (U : Ultra D) :
    ∃ w : Index D ℕ, ∀ n : ℕ, ¬ U.holds (w.agree (Test.atom n)) := by
  let a := zeroColor uncountable_lam.le
  let x (j : ℕ) := decide (U.holds (Pair.real F e a j))
  let l (j : ℕ) := lit (Pair.real F e a j) (x j)
  have hl (j : ℕ) : U.holds (l j) := by
    by_cases h : U.holds (Pair.real F e a j)
    · simpa only [l,x,decide_eq_true h,lit,ite_true] using h
    · simpa only [l,x,decide_eq_false h,lit,Bool.false_eq_true,ite_false] using
        (U.neg (Pair.real F e a j)).mpr h
  have all : (⊤ : D) ≤ ⨆ j, (l j)ᶜ := by
    rw [← compl_iInf,show (⨅ j, l j) = ⊥ from new_stream F e a x,compl_bot]
  obtain ⟨w,hw⟩ := Index.select _ all
  refine ⟨w,fun j hj => ?_⟩
  rw [Test.atom_at] at hj
  exact ((U.neg (l j)).mp (U.up (hw j) (U.meet U.top hj))) (hl j)

/-- No truth-preserving total readout into the ordinary naturals,
including a readout that is allowed to depend on the ultrafilter. -/
theorem no_natural_readout (U : Ultra D) :
    ¬ ∃ read : Index D ℕ → ℕ, ∀ w : Index D ℕ, U.holds (w.agree (Test.atom (read w))) := by
  rintro ⟨read,h⟩
  obtain ⟨w,hw⟩ := nonstandard F e U
  exact hw (read w) (h w)

/-- Ground transfer already fails on the actual table roster. -/
theorem product_collision (gch : GroundGCH) {W : Name D} {r : V → RealName D}
    (ht : Hosts.Tables W r) (read : RealName D → (ℕ → Bool)) :
    ∃ i j : V, i ≠ j ∧ coincide (r i) (r j) = ⊥ ∧ read (r i) = read (r j) :=
  collision gch (by rw [mk_arrow,lift_id,lift_id,mk_bool,mk_nat];exact le_rfl) ht.bijective read

end IU.Model1636.Integral
