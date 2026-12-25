import IUGregoryActualForcesBorelCore
import IUGregoryActualPairedBooleanNames

universe u v w

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {B : Type u} {C : Type v} {D : Type w}
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

abbrev BorelReadBank := ℕ→ℕ→EnumerationTest

def BorelReadBank.read (F : BorelReadBank) (x : ValueList) : ValueList :=
  fun i k=>decide ((F i k).eval x)

def BorelReadBank.onName (F : BorelReadBank) (V : ℕ→ℕ→B) : ℕ→ℕ→B :=
  fun i k=>enumerationBooleanValue V (F i k)

def BorelReadBank.substitute (F : BorelReadBank) : EnumerationTest→EnumerationTest
  | .atom i k b => if b then F i k else .neg (F i k)
  | .neg c => .neg (F.substitute c)
  | .conjunction cs => .conjunction (fun j=>F.substitute (cs j))

theorem BorelReadBank.substitute_read (F : BorelReadBank) (c : EnumerationTest) (x : ValueList) :
    (F.substitute c).eval x↔c.eval (F.read x) := by
  induction c with
  | atom i k b => cases b <;> simp [substitute,read,EnumerationTest.eval]
  | neg c ih => simp [substitute,EnumerationTest.eval,ih]
  | conjunction cs ih => simp [substitute,EnumerationTest.eval,ih]

theorem BorelReadBank.substitute_value (F : BorelReadBank) (c : EnumerationTest) (V : ℕ→ℕ→B) :
    enumerationBooleanValue V (F.substitute c)=enumerationBooleanValue (F.onName V) c := by
  induction c with
  | atom i k b => cases b <;> simp [substitute,onName,enumerationBooleanValue]
  | neg c ih => simp [substitute,enumerationBooleanValue,ih]
  | conjunction cs ih => simp [substitute,enumerationBooleanValue,ih]

theorem BorelReadBank.measurable_read (F : BorelReadBank) : Measurable F.read := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro k
  have V := (F i k).eval_borel
  apply measurable_to_countable
  intro x
  have et : {y | F.read y i k=true}={y | (F i k).eval y} := by ext y; simp [read]
  cases F.read x i k
  · have q : {y | F.read y i k=false}={y | (F i k).eval y}ᶜ := by
      ext y
      simp [read]
    change MeasurableSet {y | F.read y i k=false}
    rw [q]
    exact V.compl
  · change MeasurableSet {y | F.read y i k=true}
    rw [et]
    exact V

theorem exists_BorelReadBank {g : ValueList→ValueList} (mg : Measurable g) :
    ∃ F : BorelReadBank,F.read=g := by
  have h i k : ∃ c : EnumerationTest,{x | g x i k=true}={x | c.eval x} :=
    EnumerationTest.exists_code_of_borel
      (((measurable_pi_apply k).comp ((measurable_pi_apply i).comp mg)) (measurableSet_singleton true))
  choose F hF using h
  refine ⟨F,funext fun x=>funext fun i=>funext fun k=>?_⟩
  have H : g x i k=true↔(F i k).eval x := Iff.of_eq (congrArg (fun S : Set ValueList=>x∈S) (hF i k))
  cases e : g x i k
  · have q : ¬(F i k).eval x := fun h=>Bool.false_ne_true (e.symm.trans (H.mpr h))
    simp [BorelReadBank.read,q]
  · have q : (F i k).eval x := H.mp e
    simp [BorelReadBank.read,q]

theorem BorelReadBank.forces_iff (F : BorelReadBank) (V : ℕ→ℕ→B)
    {S : Set ValueList} (mS : MeasurableSet S) :
    ForcesBorel (F.onName V) S↔ForcesBorel V (F.read⁻¹' S) := by
  constructor
  · rintro ⟨c,eq,h⟩
    refine ⟨F.substitute c,?_,?_⟩
    · rw [eq]
      ext x
      exact (F.substitute_read c x).symm
    · rw [F.substitute_value,h]
  · rintro ⟨c,eq,h⟩
    obtain ⟨d,ed⟩:=EnumerationTest.exists_code_of_borel mS
    refine ⟨d,ed,?_⟩
    have same (x : ValueList) : c.eval x ↔ (F.substitute d).eval x := by
      rw [F.substitute_read,←show F.read x∈S↔d.eval (F.read x) by rw [ed]; rfl]
      exact Iff.of_eq (congrArg (fun S : Set ValueList=>x∈S) eq).symm
    rw [←F.substitute_value,←enumerationBoolean_ext V c _ same,h]

def EnumerationTest.renameRows (f : ℕ→ℕ) : EnumerationTest→EnumerationTest
  | .atom i k b => .atom (f i) k b
  | .neg c => .neg (EnumerationTest.renameRows f c)
  | .conjunction cs => .conjunction (fun j=>EnumerationTest.renameRows f (cs j))

theorem EnumerationTest.renameRows_read (f : ℕ→ℕ) (c : EnumerationTest) (x : ValueList) :
    (EnumerationTest.renameRows f c).eval x = c.eval (x∘f) := by
  induction c with
  | atom => rfl
  | neg c ih=>simp [EnumerationTest.renameRows,EnumerationTest.eval,ih]
  | conjunction cs ih=>simp [EnumerationTest.renameRows,EnumerationTest.eval,ih]

theorem EnumerationTest.renameRows_value (f : ℕ→ℕ) (c : EnumerationTest) (V : ℕ→ℕ→B) :
    enumerationBooleanValue V (EnumerationTest.renameRows f c)=enumerationBooleanValue (V∘f) c := by
  induction c with
  | atom => rfl
  | neg c ih=>simp [EnumerationTest.renameRows,enumerationBooleanValue,ih]
  | conjunction cs ih=>simp [EnumerationTest.renameRows,enumerationBooleanValue,ih]

def BorelReadBank.paired (F G : BorelReadBank) : BorelReadBank :=
  fun i k=>if i%2=0 then EnumerationTest.renameRows (fun i=>2*i) (F (i/2) k)
    else EnumerationTest.renameRows (fun i=>2*i+1) (G (i/2) k)

theorem BorelReadBank.paired_read_even (F G : BorelReadBank) (x : ValueList) :
    ((F.paired G).read x)∘(fun i=>2*i)=F.read (x∘fun i=>2*i) := by
  funext i k
  have z : 2*i%2=0 := by omega
  have w : 2*i/2=i := by omega
  simp [paired,read,z,w,Function.comp_def,EnumerationTest.renameRows_read]

theorem BorelReadBank.paired_read_odd (F G : BorelReadBank) (x : ValueList) :
    ((F.paired G).read x)∘(fun i=>2*i+1)=G.read (x∘fun i=>2*i+1) := by
  funext i k
  have w : (2*i+1)/2=i := by omega
  simp [paired,read,w,Function.comp_def,EnumerationTest.renameRows_read]

theorem BorelReadBank.paired_value (F G : BorelReadBank) (P : IndependentBooleanProduct B C D)
    (V : ℕ→ℕ→B) (W : ℕ→ℕ→C) :
    (F.paired G).onName (pairedName P V W)=pairedName P (F.onName V) (G.onName W) := by
  funext i k
  by_cases even : i%2=0
  · change enumerationBooleanValue (pairedName P V W)
      (if i%2=0 then EnumerationTest.renameRows _ _ else EnumerationTest.renameRows _ _)=
      (if i%2=0 then _ else _)
    rw [ite_eq_left even,ite_eq_left even,EnumerationTest.renameRows_value]
    have H : (pairedName P V W)∘(fun j=>2*j) = fun j b=>P.left (V j b) :=
      funext fun j=>funext fun b=>pairedName_even P V W j b
    rw [H,←enumerationBoolean_map]
    rfl
  · change enumerationBooleanValue (pairedName P V W)
      (if i%2=0 then EnumerationTest.renameRows _ _ else EnumerationTest.renameRows _ _)=
      (if i%2=0 then _ else _)
    rw [ite_eq_right even,ite_eq_right even,EnumerationTest.renameRows_value]
    have H : (pairedName P V W)∘(fun j=>2*j+1) = fun j b=>P.right (W j b) :=
      funext fun j=>funext fun b=>pairedName_odd P V W j b
    rw [H,←enumerationBoolean_map]
    rfl

end
end InvariantsUniversality.HomogeneousHost
