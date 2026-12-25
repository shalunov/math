import IUMarkedSoleckiRosterOrbitStock
import IUMarkedThreeSingletonIdealTypesStock
import IUTallTailClosedBankGenericStock
import IUTallTailMeagreStock

/-!
Theorem 9.4.1(v). The product comparison on the original head presentation.
The only instance of the weak dichotomy used here is for P-ideals. We apply
the public closed-equivalence-relation test to the eventual-equality factor
and separately to each bit row, on the public tail-roster coding.
-/
namespace InvariantsUniversality.MarkedFreeze
open Set Filter Function Topology TopologicalSpace MeasureTheory
open MarkedRoster (eventuallyEqual eventuallyEqual_equivalence T)
open JPCube (Cantor)
open ClosedBankErgodicity Submeasure
open Solecki (PIdeal)
open scoped Classical Topology

private def agreeAfter (A : Type) (n : ℕ) : Setoid (ℕ → A) where
  r x y := ∀ k ≥ n, x k = y k
  iseqv := ⟨fun _ _ _ => rfl, fun h k l => (h k l).symm,
    fun h g k l => (h k l).trans (g k l)⟩

private theorem residual_eventual {S : Set ℕ} {M : ExhaustionMass}
    (hS : SingletonTailSmall M S)
    {A : Type} [TopologicalSpace A] [T2Space A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (f : TailBits S → ℕ → A) (mf : Measurable f)
    (h : ∀ (g : TailGroup M) x, eventuallyEqual (f x) (f (g • x))) :
    ∃ z, {x | eventuallyEqual z (f x)} ∈ residual (TailBits S) := by
  have hc (n : ℕ) : IsClosed {p : (ℕ → A) × (ℕ → A) | agreeAfter A n p.1 p.2} := by
    rw [show {p : (ℕ → A) × (ℕ → A) | agreeAfter A n p.1 p.2} =
        ⋂ k, ⋂ (_ : n ≤ k), {p | p.1 k = p.2 k} by
      ext p
      simp only [mem_ofPred_eq,mem_iInter]
      rfl]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply k).comp continuous_fst)
        ((continuous_apply k).comp continuous_snd)
  have hu : Monotone (agreeAfter A) :=
    fun _ _ hle => Setoid.le_def.mpr (fun {_ _} he k hk => he k (hle.trans hk))
  obtain ⟨w,hw⟩ := tall_tail_closed_bank_generic hS (agreeAfter A) hc hu f mf h
  exact ⟨f w,hw⟩

/-- The P-ideal instance of the lower-cone test used in the proof of (v).
The countably many bit-row tests, like the real-sequence test, all use
the same input tail. -/
private theorem types_of_product_reduction (I : BorelNatIdeal) (hP : PIdeal I)
    (red : BorelRed (IdealHead I) EOneThree) :
    IsFinIdeal I ∨ IsFinPlusFullIdeal I ∨ IsJThreeIdeal I := by
  by_contra h
  obtain ⟨P,_,hP'⟩ := Solecki.rawExhaustion_of_pIdeal I hP
  let M := regularize P
  have rep : ∀ D, I.small D ↔ M.Exh D :=
    fun D => (hP' D).trans (regularize_preserves_exh P D).symm
  obtain ⟨S,hS,hnot⟩ := nonstandard_exhausted_ideal_has_nonexhausting_singleton_tail I M rep h
  obtain ⟨r,mr,hr⟩ := red
  let f : TailBits S → Matrix × Matrix := r ∘ tailRoster S
  have mf : Measurable f := mr.comp (tailRoster_measurable S)
  have hf (x y : TailBits S) : M.Exh (tailDiff S x y) ↔ EOneThree (f x) (f y) :=
    (rep _).symm.trans ((tailRoster_exact I S x y).symm.trans (hr _ _))
  have hh (g : TailGroup M) (x : TailBits S) : EOneThree (f x) (f (g • x)) :=
    (hf _ _).mp ((tailDiff_orbit M S _ _).mpr ⟨g,rfl⟩)
  obtain ⟨z,hz⟩ := residual_eventual hS (fun x => (f x).1) (measurable_fst.comp mf)
    (fun g x => (hh g x).1)
  choose b hb using fun j : ℕ => residual_eventual hS (fun x => (f x).2 j)
    ((measurable_pi_apply j).comp (measurable_snd.comp mf))
    (fun g x => (CubeTrace.e0_iff_eventual _ _).mp ((hh g x).2 j))
  let C : Set (TailBits S) := {x | eventuallyEqual z (f x).1 ∧
    ∀ j, eventuallyEqual (b j) ((f x).2 j)}
  have hC : C ∈ residual _ := by
    filter_upwards [hz, countable_iInter_mem.mpr hb] with x hx hx'
    exact ⟨hx,mem_iInter.mp hx'⟩
  let : PolishSpace Bool := PolishSpace.mk
  let : Nonempty (TailBits S) := ⟨fun _ => false⟩
  obtain ⟨x,hx⟩ := (dense_of_mem_residual hC).nonempty
  have hmeag := tall_tail_classes_meagre M S (fun hs => hnot ((rep S).mpr hs)) I rep x
  have hcomp : {y | M.Exh (tailDiff S x y)}ᶜ ∈ residual _ := hmeag
  obtain ⟨y,hy,hxy⟩ := (dense_of_mem_residual (inter_mem hC hcomp)).nonempty
  apply hxy
  apply (hf x y).mpr
  exact ⟨eventuallyEqual_equivalence.trans (eventuallyEqual_equivalence.symm hx.1) hy.1,
    fun j => (CubeTrace.e0_iff_eventual _ _).mpr
      (eventuallyEqual_equivalence.trans (eventuallyEqual_equivalence.symm (hx.2 j)) (hy.2 j))⟩

private theorem firstFactor : BorelRed EOne EOneThree :=
  ⟨fun x => (x,fun _ _ => false), measurable_id.prodMk measurable_const,
    fun _ _ => ⟨fun h => ⟨h,MarkedRoster.eThree_equivalence.refl _⟩, fun h => h.1⟩⟩

/-- All three product comparisons in 9.4.1(v), with no restriction on the
ideal beyond the standing Borel ideal hypotheses. -/
theorem marked_product_boundary (I : BorelNatIdeal) :
    ((BorelRed (IdealHead I) EOneThree ∧ ¬ BorelRed EOneThree (IdealHead I)) ↔
      IsFinIdeal I ∨ IsFinPlusFullIdeal I) ∧
    (PIdeal I → ¬ (IsFinIdeal I ∨ IsFinPlusFullIdeal I) →
      ¬ BorelRed (IdealHead I) EOneThree ∧ ¬ BorelRed EOneThree (IdealHead I)) ∧
    (¬ PIdeal I → BorelRed EOneThree (IdealHead I)) := by
  have types (p : PIdeal I) (r : BorelRed (IdealHead I) EOneThree) :
      IsFinIdeal I ∨ IsFinPlusFullIdeal I := by
    rcases types_of_product_reduction I p r with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact (marked_power_not_eOneThree ((idealHead_jThree_bireduction I h).2.trans r)).elim
  have nonP := Solecki.eOneThree_idealHead_of_not_pIdeal I
  refine ⟨⟨fun h => types (Classical.byContradiction fun hn => h.2 (nonP hn)) h.1, ?_⟩,
    fun p h => ⟨fun r => h (types p r),
      fun r => Solecki.not_eOne_idealHead_of_pIdeal I p (firstFactor.trans r)⟩, nonP⟩
  intro h
  have r : BorelRed (IdealHead I) T.r := h.elim
    (fun h' => (idealHead_fin_bireduction I h').1)
    (fun h' => (idealHead_finPlusFull_bireduction I h').1)
  exact ⟨r.trans marked_to_eOneThree, fun q => eOne_not_marked
    (firstFactor.trans (q.trans r))⟩

end InvariantsUniversality.MarkedFreeze

#print axioms InvariantsUniversality.MarkedFreeze.marked_product_boundary
