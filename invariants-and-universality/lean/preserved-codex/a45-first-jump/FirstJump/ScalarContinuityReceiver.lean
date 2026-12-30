import FirstJump.Scalar.Internal
import FirstJump.HitInternal

/-!
The chosen scalar output depends continuously on the coefficient tape
at every nondyadic output. Both the coefficient length and the output
length in this assertion are internal to the model.
-/
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Cubical RR.Internal.Reading
open FirstJump.Scalar.Internal
noncomputable section
namespace FirstJump.ScalarContinuityReceiver
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

/-- Definability holds even when the fixed input is not random. -/
theorem mapD (z : Real M) : MapD (fun r => transform r z) :=
  fun r => transformD M r (RV.const z)

theorem dt : ∀ x z : Real M, MartinLof x z → MapD (fun r => transform r z) :=
  fun _ z _ => mapD z

/-- If the output is unique, the closed cell tests at a single
internal depth already force any requested prefix of that output. -/
theorem force_prefix {R T z y : Real M}
    (unique : ∀ v, Graph R T z v → v = y) (k : N M) :
    ∃ n, ∀ v, Cell R T z v n → Agree y v k := by
  let P := fun n v => k ≤ n ∧ (Cell R T z v n → Agree y v k)
  have d : ChoiceDef M P := fun n v => ((Num.const _).le n).and
    ((cellD (RV.const _) (RV.const _) (RV.const _) v n).imp
      (agreeD (RV.const _) v (Num.const _)))
  have localP (n) : Local n (P n) := by
    intro v w a u
    refine ⟨u.1,fun t => ?_⟩
    have c : Cell R T z v n := by
      unfold Cell
      rw [rank_agree a]
      exact t
    exact fun i l => (u.2 c i l).trans (a i (tll l u.1))
  have up (m n) (l : m ≤ n) (v) (p : P m v) : P n v :=
    ⟨ll p.1 l,fun c => p.2 (cell_mono l c)⟩
  have has (v) : ∃ n, P n v := by
    by_cases g : Graph R T z v
    · obtain rfl := unique v g
      exact ⟨k,refl _,fun _ _ _ => rfl⟩
    obtain ⟨n,h⟩ := not_forall.mp g
    exact ⟨plus k n,leP _ _,fun c => (h (cell_mono (leQ _ _) c)).elim⟩
  obtain ⟨n,b⟩ := bounded_stage d localP up has
  exact ⟨n,fun v => (b v).2⟩

theorem continuous_of_nondyadic {r z : Real M} (h : NonDyadic (transform r z)) :
    HitInternal.ContinuousAt (fun b => transform b z) r := by
  intro k
  obtain ⟨n,p⟩ := force_prefix (fun _ g => unique_image h (transform_graph r z) g) k
  refine ⟨ev n,fun s a => p _ ?_⟩
  obtain ⟨l,t⟩ := pair_agreement a
  unfold Cell
  rw [rank_agree l,rank_agree t]
  exact transform_graph s z n

/-- A single marginal exceptional cover at cost 2⁻ʰ controls
discontinuity at all output lengths, including nonstandard lengths. -/
theorem ct : ∀ x z : Real M, MartinLof x z → ∀ h, Thin (fun r =>
    ¬HitInternal.ContinuousAt (fun b => transform b z) r) h := by
  intro x z v h
  obtain ⟨l,g,s⟩ := strip_exists (bit_interior (random_nondyadic v))
  obtain ⟨_,_,_,ae⟩ := marginal g s z
  obtain ⟨E,b,u⟩ := ae h
  exact ⟨E,b,fun r a => byContradiction
    (fun t => a (continuous_of_nondyadic (u r t).1))⟩

end FirstJump.ScalarContinuityReceiver
