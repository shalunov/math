module
public import SuccessiveRootsRawRecordsExact

@[expose] public section
universe u v
namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical BigOperators InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
open InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
open InvariantsUniversality.Coordinates
noncomputable section

variable {S : Type u} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S] {j s : ℕ}
variable (hS : ∀ t : S, ∃ m : ℕ, 0 < m ∧ m • t = 0)
variable (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x))

include ha hn in
theorem mixedOnly_recorded (b : Table S j (Values s)) (r : Recorded (fun a => b a)) (n : ℕ) :
    Nonempty (Recorded (fun a => mixedOnly hS b n a)) :=
  atoms_recorded _ _ (mixedRaw_recorded hS ha hn b r n)

theorem freeOnly_recorded (f : (Fin j → Labels S) → Values s) (r : Recorded f) :
    Nonempty (Recorded (fun a => freeOnly f a)) :=
  atoms_recorded _ _ (freeRaw_recorded f r)

include ha hn in
theorem mixedCorrection_recorded (b : Table S j (Values s)) (r : Recorded (fun a => b a)) (n : ℕ) :
    Nonempty (Recorded (mixedCorrection hS b n)) := by
  obtain ⟨t⟩ := mixedOnly_recorded hS ha hn b r (n+1)
  let q (y : Fin j → Labels S) (i : Fin j) := nextStage S n (freeOne S (y i))
  have hq : Measurable q := by
    apply Measurable.of_eval
    intro i
    change Measurable (fun y : Fin j → Labels S => nextStage S n (atomValue (.inr (y i))))
    exact (nextStage_measurable ha hn n).comp
      ((atomValue_measurable.comp measurable_inr).comp (measurable_pi_apply i))
  change Nonempty (Recorded ((fun a => mixedOnly hS b (n+1) a) ∘ q))
  exact ⟨t.pull q hq⟩

abbrev Generators (S : Type u) (j s : ℕ) [AddCommGroup S] [MeasurableSpace S] :=
  { f : (Fin j → Labels S) → Values s // Nonempty (Recorded f) }

def generatorRecursion (b : Table S j (Values s)) (r : Recorded (fun a => b a)) :
    ℕ → Generators S j s
  | 0 => ⟨fun _ => 0,⟨Recorded.zero⟩⟩
  | n+1 =>
    let prev := generatorRecursion b r n
    let dif := prev.property.some.sub ((mixedCorrection_recorded hS ha hn b r n).some)
    let hd : 0 < (n+2)^j := pow_pos (by omega) _
    ⟨dif.root ((n+2)^j) hd,⟨dif.rootRecorded ((n+2)^j) hd⟩⟩

theorem generatorRecursion_eq (b : Table S j (Values s)) (r : Recorded (fun a => b a))
    (n : ℕ) (y : Fin j → Labels S) :
    (generatorRecursion hS ha hn b r n).val y = mixedCorrection hS b n y +
      (n+2)^j • (generatorRecursion hS ha hn b r (n+1)).val y := by
  rw [generatorRecursion]
  rw [Recorded.root_draw]
  abel

def recordedStage (b : Table S j (Values s)) (r : Recorded (fun a => b a)) (n : ℕ) :
    Table (Stage S) j (Values s) :=
  completedStage hS b (fun k => (generatorRecursion hS ha hn b r k).val) n

theorem recordedStage_step (b : Table S j (Values s)) (r : Recorded (fun a => b a))
    (n : ℕ) (x : Fin j → Stage S) :
    recordedStage hS ha hn b r (n+1) (fun i => nextStage S n (x i)) = recordedStage hS ha hn b r n x :=
  (congrArg (fun f : Table (Stage S) j (Values s) => f x)
    (completedStage_step hS b _ (generatorRecursion_eq hS ha hn b r) n)).symm

theorem recordedStage_recorded (b : Table S j (Values s)) (r : Recorded (fun a => b a)) (n : ℕ) :
    Nonempty (Recorded (fun a => recordedStage hS ha hn b r n a)) := by
  obtain ⟨mr⟩ := mixedOnly_recorded hS ha hn b r n
  obtain ⟨fr⟩ := freeOnly_recorded _ (generatorRecursion hS ha hn b r n).property.some
  exact ⟨mr.add fr⟩

theorem recordedStage_extends (b : Table S j (Values s)) (r : Recorded (fun a => b a))
    (i : Fin j) (n : ℕ) (x : Fin j → S) :
    recordedStage hS ha hn b r n (fun i => baseIn S (x i)) = b x := by
  let a := (fun i => baseIn S (x i))
  let m := annihilator hS (x i)
  let hm := annihilator_pos hS (x i)
  change mixedOnly hS b n a + freeOnly _ a = b x
  rw [freeOnly_with _ _ i (x i) rfl,add_zero,
    mixedOnly_with hS b n m hm a i (x i) rfl (annihilator_kills hS (x i))]
  change b (fun k => (stageMap S n (clearStage n m) (le_clearStage n m hm) (baseIn S (x k))).1)=b x
  simp only [stageMap_base]
  rfl

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.recordedStage_step
#print axioms InvariantsUniversality.SuccessiveRoots.recordedStage_recorded
#print axioms InvariantsUniversality.SuccessiveRoots.recordedStage_extends
