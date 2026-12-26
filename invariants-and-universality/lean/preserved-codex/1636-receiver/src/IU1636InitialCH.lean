import IU1636FinalPowers
import IU1636FullClosed
import IU1636Cardinal

/-! The arithmetic at the intermediate stage in §16.3.6.
Countable closure decides the entire stream on a dense set.
Ground lists therefore suffice locally for all mixed sequences. -/
noncomputable section
namespace IU.Model1636
open Cardinal EastonGround LockedRows
open DeltaCount (Stage)
variable {P : Type} [Preorder P]
local notation "B" => PosetRO P

def groundReal (P : Type) [Preorder P] (r : Stage (ℵ₀ : Cardinal.{0}) → Bool)
    (n : Stage (ℵ₀ : Cardinal.{0})) : PosetRO P :=
  if r n then ⊤ else ⊥

/-- A single strengthening decides even a countable family of reals.
The two countable coordinates are decided together. -/
theorem decide_countable_reals {J : Type} (hJ : #J ≤ ℵ₀)
    (hc : SparseSpectrum.ClosedBelow (ℵ_ 1) P) (t : J → Stage (ℵ₀ : Cardinal.{0}) → B) (p : P) :
    ∃ q ≤ p, ∃ r : J → Stage (ℵ₀ : Cardinal.{0}) → Bool,
      ∀ j, condition q ≤ IU1635.sameBits P (t j) (groundReal P (r j)) := by
  have hsmall : #(J × Stage (ℵ₀ : Cardinal.{0})) < ℵ_ 1 := by
    rw [mk_prod,lift_id,lift_id,mk_ord_toType]
    exact ((mul_le_mul' hJ le_rfl).trans_eq (mul_eq_self le_rfl)).trans_lt aleph0_lt_aleph_one
  let branch (i : J × Stage (ℵ₀ : Cardinal.{0})) (b : Bool) : B :=
    biimp (t i.1 i.2) (if b then ⊤ else ⊥)
  have total (i : J × Stage (ℵ₀ : Cardinal.{0})) : condition p ≤ ⨆ b, branch i b := by
    apply le_top.trans
    rw [← sup_compl_eq_top (x := t i.1 i.2)]
    exact sup_le (le_iSup_of_le true (by simp [branch,biimp]))
      (le_iSup_of_le false (by simp [branch,biimp]))
  obtain ⟨q,hq,r,hr⟩ := ro_decide_short _ hc hsmall branch p total
  exact ⟨q,hq,fun j n => r (j,n),fun j => le_iInf fun n => hr (j,n)⟩

/-- The upper list is ground. For a shorter list of mixed subsets,
complement its diagonal on a ground injection into the checked naturals. -/
theorem initial_ch [Nonempty P] (ch : Cardinal.continuum.{0} = ℵ_ 1)
    (hc : SparseSpectrum.ClosedBelow (ℵ_ 1) P) : IU1635.PowerEq P ℵ₀ (ℵ_ 1) := by
  constructor
  · have size : #(Stage (ℵ_ 1 : Cardinal.{0})) = #((Stage (ℵ₀ : Cardinal.{0})) → Bool) := by
      rw [mk_arrow,lift_id,lift_id,mk_ord_toType,mk_ord_toType,mk_bool]
      exact ch.symm
    obtain ⟨e⟩ := Cardinal.eq.mp size
    refine ⟨fun i => groundReal P (e i),fun t => ?_⟩
    apply eq_top_of_all_roSet
    intro p
    apply (roSet_iSup _ p).mpr
    intro q _
    obtain ⟨s,hs,r,hr⟩ := decide_countable_reals (show #Unit ≤ ℵ₀ by simp)
      hc (fun _ => t) q
    obtain ⟨i,hi⟩ := e.surjective (r ())
    exact ⟨s,hs,i,(condition_le_iff _ _).mp (by simpa only [hi] using hr ())⟩
  · intro μ hμ f
    have hle : #(Stage μ) ≤ #(Stage (ℵ₀ : Cardinal.{0})) := by
      rw [mk_ord_toType,mk_ord_toType]
      exact lt_aleph_one_iff.mp hμ
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
    let g := Function.extend e (fun i => (f i (e i))ᶜ) (fun _ => ⊥)
    refine ⟨g,fun i => bot_unique ((iInf_le _ (e i)).trans ?_)⟩
    change biimp (g (e i)) (f i (e i)) ≤ ⊥
    unfold g biimp
    rw [e.injective.extend_apply, himp_compl]
    have h (x : B) : (xᶜ ⇨ x) = x := by
      simpa only [compl_compl] using himp_compl xᶜ
    rw [h, inf_compl_eq_bot]

/-- The checked ℵ₂-list enumerating all ground countable sequences
covers every mixed sequence locally, at the very same coordinates. -/
theorem name_countable_power (ch : Cardinal.continuum.{0} = ℵ_ 1)
    (hc : SparseSpectrum.ClosedBelow (ℵ_ 1) P) :
    ∃ f : Stage (ℵ_ 2 : Cardinal.{0}) → ℕ → Stage (ℵ_ 2 : Cardinal.{0}),
    ∀ t : ℕ → IU1632.Index B (Stage (ℵ_ 2 : Cardinal.{0})),
      (⨆ i, ⨅ n, (t n).piece (f i n)) = ⊤ := by
  have size : #(Stage (ℵ_ 2 : Cardinal.{0})) = #(ℕ → (Stage (ℵ_ 2 : Cardinal.{0}))) := by
    rw [mk_arrow,lift_id,lift_id,mk_ord_toType,mk_nat,countable_power_of_ch ch]
  obtain ⟨e⟩ := Cardinal.eq.mp size
  refine ⟨e,fun t => ?_⟩
  apply eq_top_of_all_roSet
  intro p
  apply (roSet_iSup _ p).mpr
  intro q _
  obtain ⟨s,hs,a,ha⟩ := ro_decide_short _ hc (show #ℕ < (ℵ_ 1 : Cardinal.{0}) by
    rw [mk_nat]; exact aleph0_lt_aleph_one) (fun n => (t n).piece) q
    (fun n => by rw [(t n).total]; exact le_top)
  obtain ⟨i,hi⟩ := e.surjective a
  exact ⟨s,hs,i,(condition_le_iff _ _).mp (by rw [hi]; exact le_iInf ha)⟩

#print axioms decide_countable_reals
#print axioms initial_ch
#print axioms name_countable_power
end IU.Model1636
