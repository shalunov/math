import IUGregoryActualBorelReadBank
import IUGregoryActualPairedRosterBooleanTests

universe u v w

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {B : Type u} {C : Type v} {D : Type w}
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

namespace BorelReadBank

def covers (F : BorelReadBank) (V : ℕ→ℕ→B) : Set (Set B) :=
  ⋃ i,⋃ k,enumerationBooleanCovers V (F i k)

theorem covers_countable (F : BorelReadBank) (V : ℕ→ℕ→B) :
    (F.covers V).Countable :=
  countable_iUnion fun i=>countable_iUnion fun k=>enumerationBooleanCovers_countable V (F i k)

theorem covers_top (F : BorelReadBank) (V : ℕ→ℕ→B) {S : Set B} (h : S∈F.covers V) :
    sSup S=⊤ := by
  obtain ⟨i,hi⟩:=mem_iUnion.mp h
  obtain ⟨k,hk⟩:=mem_iUnion.mp hi
  exact enumerationBooleanCovers_top V (F i k) hk

theorem read_of_respects (F : BorelReadBank) (V : ℕ→ℕ→B) (R : BooleanRead B)
    (h : R.respects (F.covers V)) :
    booleanReadEnumeration R (F.onName V)=F.read (booleanReadEnumeration R V) := by
  funext i k
  have hr := enumerationBoolean_read V (F i k) R
    (fun S hS=>h S (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨k,hS⟩⟩))
  change decide (enumerationBooleanValue V (F i k)∈R.yes)=decide ((F i k).eval _)
  by_cases b : enumerationBooleanValue V (F i k)∈R.yes
  · have t := hr.mp b
    simp [b,t]
  · have t : ¬(F i k).eval (booleanReadEnumeration R V) := fun u=>b (hr.mpr u)
    simp [b,t]

end BorelReadBank
theorem forcesBorel_code_value {V : ℕ→ℕ→B} {S : Set ValueList} (c : EnumerationTest)
    (eq : ∀ x,c.eval x↔x∈S) :
    ForcesBorel V S↔enumerationBooleanValue V c=⊤ := by
  constructor
  · rintro ⟨d,he,hd⟩
    have same (x) : c.eval x↔d.eval x := by rw [eq x,he]; rfl
    rw [enumerationBoolean_ext V c d same,hd]
  · intro h
    exact ⟨c,by ext x; exact (eq x).symm,h⟩

theorem force_pair_same_roster (P : IndependentBooleanProduct B C D)
    (V : ℕ→ℕ→B) (W : ℕ→ℕ→C) (F G : BorelReadBank)
    (H : ForcesBorel (pairedName P V W)
      {x | range (F.read (evenRead x))=range (G.read (oddRead x))}) :
    enumerationBooleanValue (pairedName P (F.onName V) (G.onName W)) pairedRangeTest=⊤ := by
  let S : Set ValueList := {x | range (evenRead x)=range (oddRead x)}
  have eq x : pairedRangeTest.eval x↔x∈S := pairedRangeTest_read x
  have mS : MeasurableSet S := by
    have e : S={x | pairedRangeTest.eval x} := by ext x; exact (eq x).symm
    exact e.symm ▸ pairedRangeTest.eval_borel
  have E : {x | range (F.read (evenRead x))=range (G.read (oddRead x))}=
      (F.paired G).read⁻¹' S := by
    ext x
    change (range (F.read (evenRead x))=range (G.read (oddRead x)))↔
      (range (((F.paired G).read x)∘fun i=>2*i)=range (((F.paired G).read x)∘fun i=>2*i+1))
    rw [F.paired_read_even G,F.paired_read_odd G]
    rfl
  have h := ((F.paired G).forces_iff (pairedName P V W) mS).mpr (E ▸ H)
  rw [F.paired_value G P V W] at h
  exact (forcesBorel_code_value _ eq).mp h

theorem forcesBorel_left_on_pair
    (P : IndependentBooleanProduct B C D) {V : ℕ→ℕ→B} (W : ℕ→ℕ→C)
    {S : Set ValueList} (h : ForcesBorel V S) :
    ForcesBorel (pairedName P V W) (evenRead⁻¹' S) := by
  obtain ⟨c,e,hc⟩:=h
  let f (i : ℕ) := 2*i
  refine ⟨EnumerationTest.renameRows f c,?_,?_⟩
  · rw [e]
    ext x
    change c.eval (evenRead x)↔(EnumerationTest.renameRows f c).eval x
    rw [EnumerationTest.renameRows_read]
    rfl
  · rw [EnumerationTest.renameRows_value]
    have eq : (pairedName P V W)∘f=fun i k=>P.left (V i k) :=
      funext fun i=>funext fun k=>pairedName_even P V W i k
    rw [eq,←enumerationBoolean_map,hc,map_top]

theorem forcesBorel_right_on_pair
    (P : IndependentBooleanProduct B C D) (V : ℕ→ℕ→B) {W : ℕ→ℕ→C}
    {S : Set ValueList} (h : ForcesBorel W S) :
    ForcesBorel (pairedName P V W) (oddRead⁻¹' S) := by
  obtain ⟨c,e,hc⟩:=h
  let f (i : ℕ) := 2*i+1
  refine ⟨EnumerationTest.renameRows f c,?_,?_⟩
  · rw [e]
    ext x
    change c.eval (oddRead x)↔(EnumerationTest.renameRows f c).eval x
    rw [EnumerationTest.renameRows_read]
    rfl
  · rw [EnumerationTest.renameRows_value]
    have eq : (pairedName P V W)∘f=fun i k=>P.right (W i k) :=
      funext fun i=>funext fun k=>pairedName_odd P V W i k
    rw [eq,←enumerationBoolean_map,hc,map_top]

end
end InvariantsUniversality.HomogeneousHost
