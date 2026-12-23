module
public import SuccessiveRootsGluingExact

@[expose] public section
universe u
namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical BigOperators InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
open InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
noncomputable section

variable {S : Type u} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S] {j s : ℕ}
variable (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x))
variable (hS : ∀ t : S, ∃ m : ℕ, 0 < m ∧ m • t = 0)

theorem normalPackets_measurable : Measurable (normalPackets : (Fin j → H S) → (Fin j → Packet S)) :=
  Measurable.of_eval (fun i => (measurable_subtype_coe.comp normalEquiv_measurable).comp (measurable_pi_apply i))

theorem chooseStage_measurable : Measurable (chooseStage : (Fin j → Packet S) → ℕ) :=
  (measurable_of_countable (fun b : Fin j → ℕ => Finset.univ.sup b)).comp
    (Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i)))

def packetAt (n : ℕ) (p : Packet S) : Stage S :=
  if h : p.1 ≤ n then stageMap S p.1 n h p.2 else 0

include ha hn in
theorem packetAt_measurable (n : ℕ) : Measurable (packetAt n : Packet S → Stage S) := by
  let f (k : ℕ) (p : Packet S) := if h : k ≤ n then stageMap S k n h p.2 else 0
  have h (k : ℕ) : Measurable (f k) := by
    by_cases h : k ≤ n
    · simpa only [f,dite_eq_left h,Function.comp_def] using (stageMap_measurable ha hn h).comp
        (measurable_snd : Measurable (Prod.snd : Packet S → Stage S))
    · simpa only [f,dite_eq_right h] using (measurable_const : Measurable (fun _ : Packet S => (0:Stage S)))
  exact measurable_countable_cases _ measurable_fst f h

include ha hn in
def glueRecord (f : ℕ → Table (Stage S) j (Values s)) (r : ∀ n, Recorded (fun a => f n a)) :
    Recorded (gluedFunction f) := by
  let F (n : ℕ) (a : Fin j → H S) := f n (fun i => packetAt n (normalPackets a i))
  have hr (n : ℕ) : Recorded (F n) := by
    apply (r n).pull
    apply Measurable.of_eval
    intro i
    exact (packetAt_measurable ha hn n).comp ((measurable_pi_apply i).comp normalPackets_measurable)
  let rr := Recorded.casesCountable hr (fun a => chooseStage (normalPackets a))
    (chooseStage_measurable.comp normalPackets_measurable)
  have he : gluedFunction f = (fun a => F (chooseStage (normalPackets a)) a) := by
    funext a
    unfold gluedFunction
    change f _ _ = f _ _
    congr 1
    funext i
    simp only [packetAt,dite_eq_left (chooseStage_le (normalPackets a) i)]
    rfl
  exact he.symm ▸ rr

include hS ha hn in
theorem successive_roots_extend_form (b : Table S j (Values s)) (r : Recorded (fun a => b a))
    (hj : 0 < j) :
    ∃ f : Table (H S) j (Values s), Nonempty (Recorded (fun a => f a)) ∧
      ∀ x : Fin j → S, f (fun i => baseEmbed S (x i)) = b x := by
  let F := recordedStage hS ha hn b r
  let hc : CompatibleTables F := recordedStage_step hS ha hn b r
  refine ⟨gluedTable F hc,
    ⟨glueRecord ha hn F (fun n => (recordedStage_recorded hS ha hn b r n).some)⟩,
    fun x => ?_⟩
  have he : (fun i => baseEmbed S (x i)) = (fun i => fromStage S 0 (baseIn S (x i))) :=
    funext (fun i => baseEmbed_stage 0 (x i))
  rw [he,gluedTable_at]
  exact recordedStage_extends hS ha hn b r ⟨0,hj⟩ 0 x

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.successive_roots_extend_form
