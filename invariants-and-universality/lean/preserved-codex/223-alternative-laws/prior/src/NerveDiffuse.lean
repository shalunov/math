import NerveSections

/-! An internal Borel code for an individual row fiber. No countable
external unions of singletons are needed for diffuseness. -/

open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
noncomputable section
namespace IU223
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {M : U} {Z : TransitiveZF M} {α : Type*} {I J : Type} {A : Box Z α}
open IU1082 (Code)
open MeasureTheory
open InvariantsUniversality.Chapter4.Eggleston (cantorXorShift measurable_cantorXorShift
  probability_eq_haar_of_xor_invariant)
open InvariantsUniversality.Chapter8.ClassHitTests (fairHaar_atomless)

theorem row_fair (n : ℕ) : MeasurePreserving (rowTape n) fairHaar fairHaar := by
  have h : Measurable (rowTape n) := Measurable.of_eval fun i => measurable_pi_apply (Nat.pair n i)
  have : IsProbabilityMeasure (fairHaar.map (rowTape n)) := ⟨by rw [Measure.map_apply h MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  refine ⟨h,probability_eq_haar_of_xor_invariant _ ?_⟩
  intro a
  let b : Tape := fun k => a k.unpair.2
  have e : cantorXorShift a ∘ rowTape n = rowTape n ∘ cantorXorShift b := by
    funext x i
    simp [cantorXorShift,rowTape,b]
  have u : fairHaar.map (cantorXorShift b) = fairHaar :=
    InvariantsUniversality.JPCube.fairHaar_translate b
  rw [Measure.map_map (measurable_cantorXorShift a) h,e,
    ← Measure.map_map h (measurable_cantorXorShift b),u]

def missBit (n : ℕ) (r : R M) (k : ℕ) : Code :=
  if r.val k = true then (Code.bit (Nat.pair n k)).neg else Code.bit (Nat.pair n k)

def fiberCode (n : ℕ) (r : R M) : Code := (Code.join (missBit n r)).neg

theorem fiber_inside (Z : TransitiveZF M) (n : ℕ) (r : R M) :
    (fiberCode n r).raw ∈ M := by
  apply code_neg Z
  apply code_union (Z:=Z)
  have k : Num (N Z) id := V.self _
  have m := ((Num.const n).pair k).v
  have d : D (N Z) (fun i => r.val i = true) :=
    (k.v.mem (V.const r.property)).congr (fun i => IU1082.mem_real _ i)
  apply (condVal d ((V.const (Z.natural 0)).pairing m) m).congr
  intro i
  unfold missBit
  split <;> rfl

theorem fiber_exact (n : ℕ) (r : R M) :
    (fiberCode n r).denote = rowTape n ⁻¹' {r.val} := by
  ext x
  simp only [fiberCode,Code.denote,Set.mem_compl_iff,Set.mem_iUnion,not_exists,
    Set.mem_preimage,Set.mem_singleton_iff,funext_iff]
  apply forall_congr'
  intro i
  cases h : r.val i <;> cases t : x (Nat.pair n i) <;>
    simp [missBit,h,Code.denote,rowTape,t]

theorem row_avoids (Z : TransitiveZF M) (n : ℕ) (r : R M) :
    Full fun x => row Z n x ≠ r := by
  have : NullSingletonClass fairHaar := fairHaar_atomless
  refine ⟨fiberCode n r,fiber_inside Z n r,?_,?_⟩
  · rw [fiber_exact,(row_fair n).measure_preimage (measurableSet_singleton _).nullMeasurableSet,
      measure_singleton]
  · rw [fiber_exact]
    exact fun _ h e => h (congrArg Subtype.val e)

variable {L : ListIndex Z I} {K : ListIndex Z J}
variable (a : Base L) (F : Family L K)
variable (Q : FairRules Z)
include Q

theorem no_fixed_cone (i : I) (y : R M) :
    Full fun x => ¬ ActualTuringLe (sample a x i).val y.val := by
  have cd : D ((Re Z).prod (Re Z)) (fun p => row Z (L.slot i) p.2 ≠ p.1) := by
    have v := vrow (A:=(Re Z).prod (Re Z)) (x:=fun p => p.2.val)
      (V.snd _ _) (Num.const (L.slot i))
    apply (v.eq (V.fst _ _)).not.congr
    exact fun _ => not_congr ⟨fun he => Subtype.ext (IU1082.real_injective he), fun he => congrArg (fun r : R M => real r.val) he⟩
  apply (full_cone Q cd y (fun r _ => row_avoids Z _ r)).mono
  intro x hx h
  exact hx (row Z (L.slot i) x)
    ((join_tape_right_reducible _ _).trans h) rfl

theorem shared_not_constant (i : I) (j : J) :
    Full fun x => ¬ Positive (fun y => lower (sample a x i) (out a F j y)) := by
  have h : D ((Re Z).prod (Re Z))
      (fun p => ¬ lower (sample a p.2 i) (out a F j p.1)) :=
    (dlower (r:=fun p => sample a p.2 i)
      (vsample a (x:=Prod.snd) (i:=fun _ => i) (V.snd _ _) (V.const (L.box.mem i)))
      (vout a F (x:=Prod.fst) (j:=fun _ => j) (V.fst _ _) (V.const (K.box.mem j)))).not
  have e : Full fun y => Full fun x => ¬ lower (sample a x i) (out a F j y) := by
    apply full_of_all Z
    intro y
    obtain ⟨v,hv⟩ := out_deg a F j y
    simp only [hv,lower_deg]
    exact no_fixed_cone a Q i v
  exact (Q.transpose h e).mono fun _ u k => k u

end IU223
