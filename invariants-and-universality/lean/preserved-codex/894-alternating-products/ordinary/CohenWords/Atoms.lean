import CohenWords.Bins
open Set MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.MissingMass (join split_join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
open Filter
noncomputable section
namespace CohenWords
local notation "R" => ActualTotalRecursiveIn
local notation "D" => ActualDegrees
local notation "δ" => actualDegree
local infixl:65 " ⊔ₜ " => fun x y => join (x,y)
local infix:50 " ≤ₜ " => ActualTuringLe
set_option maxHeartbeats 2500000
set_option maxRecDepth 4400
variable {A B G Z V S W T X Y : Tape}

open FirstJump.Prescribed (Fits fits_self cover fits_mask tape_eq)
variable {P Q : Tape → ℕ → Prop} {f g : ℕ → ℕ} {U : Tape → ℕ → ℕ → Prop}

open Letter
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at rawCylinder_open)
open InvariantsUniversality.Chapter8.MissingMass (join_continuous)
variable {Tst : ℕ → ℕ → Prop} {i w n j : ℕ}

open Encodable
variable {a b c d e h : ℕ → ℕ} {k m r : ℕ}

def Atom (r : ℕ) (x : Tape) (i : Bin k) :=
  {y | ∃ z, addr k z = i ∧ WritesPrefix r k x y z}

theorem atom_iff (r k : ℕ) (x y z : Tape) :
    y ∈ Atom r x (addr k z) ↔ WritesPrefix r k x y z := by
  constructor
  · rintro ⟨u,b,p⟩ i h
    rw [show tapeNat z i = tapeNat u i from congrArg Bool.toNat (((addr_eq _ _ _).mp b i h).symm)]
    exact p i h
  exact fun a => ⟨z,rfl,a⟩

theorem atom_open (r : ℕ) (x : Tape) (i : Bin k) : IsOpen (Atom r x i) := by
  obtain ⟨b,_,g⟩ := Finset.mem_image.mp i.property
  have h : addr k b.testBit = i := Subtype.ext g
  rw [← h]
  have p : Opens x (fun y _ => WritesPrefix r k x y b.testBit) :=
    op_all (f:=fun _ => k) (U:=fun y _ l => program x r y l (tapeNat b.testBit l))
      (.const k) ((program_given x r).read .right (digit_r (.const b) .right))
  have e : Atom r x (addr k b.testBit) = {y | WritesPrefix r k x y b.testBit} :=
    Set.ext fun _ => atom_iff _ _ _ _ _
  rw [e]
  exact p.topology 0

theorem atom_unique (x : Tape) {a b : Bin k} (p : Y ∈ Atom r x a) (q : Y ∈ Atom r x b) :
    a = b := by
  obtain ⟨u,rfl,t⟩ := p
  obtain ⟨v,rfl,s⟩ := q
  exact (addr_eq _ _ _).mpr fun i h => tape_eq (program_fn x r Y i _ _ (t i h) (s i h))

theorem atom_total (r k : ℕ) (x : Tape) : ∑ i : Bin k, fairHaar.real (Atom r x i) ≤ 1 := by
  have d : (↑(Finset.univ : Finset (Bin k)) : Set (Bin k)).PairwiseDisjoint (Atom r x) := by
    intro a _ b _ h
    exact Set.disjoint_left.mpr fun _ u v => h (atom_unique x u v)
  rw [← measureReal_biUnion_finset d (fun i _ => (atom_open _ _ i).measurableSet)]
  exact measureReal_le_one

def cost (r : ℕ) (x : Tape) (H : Bin k → Bool) :=
  ∑ i : Bin k, if H i then fairHaar.real (Atom r x i) else 0

theorem law_cost (r : ℕ) (x : Tape) (H : Bin k → Bool) (a : lock j = k)
    (h : ∀ y, tagWord j y ↔ H (addr k y) = true) :
    fairHaar.real (Law r j x) = cost r x H := by
  let group := Finset.univ.filter (fun i => H i = true)
  have u : Law r j x = ⋃ i ∈ group, Atom r x i := by
    ext y
    simp only [law_iff,h,a,mem_iUnion,group,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨z,b,t⟩
      exact ⟨_,b,z,rfl,t⟩
    rintro ⟨i,b,z,rfl,t⟩
    exact ⟨z,b,t⟩
  have d : (↑group : Set (Bin k)).PairwiseDisjoint (Atom r x) := by
    intro a _ b _ v
    exact Set.disjoint_left.mpr fun _ p q => v (atom_unique x p q)
  rw [u,measureReal_biUnion_finset d (fun i _ => (atom_open _ _ i).measurableSet)]
  exact Finset.sum_filter (fun i => H i = true) (fun i => fairHaar.real (Atom r x i))

theorem mixed_bins (k n d r e f : ℕ) (A : Tape) (H : Bin k → Bool) :
    ∃ j, (∀ x, fairHaar.real (Law r (key n d j) x) = cost r x H) ∧
      ∀ X V S Z, run e (data X) = data V → run f (data X) = data S →
        run r (data (A ⊔ₜ V ⊔ₜ S)) = data Z → H (addr k Z) = true →
        cost r (A ⊔ₜ V) H < 1 / (2:ℝ)^(d+n+2) → forward L A r e f X (key n d j) := by
  obtain ⟨j,g⟩ := table_words k H
  have a (x : Tape) := law_cost r x H (g n d).1 (g n d).2
  refine ⟨j,a,fun X V S Z u v z t h => mix_table u v z (((g n d).2 _).mpr t) ?_⟩
  rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by unfold credit fairTestBudget;finiteness),
    ← measureReal_def,a,credit_real]
  simpa only [depth,key,Nat.unpair_pair] using h

end CohenWords
