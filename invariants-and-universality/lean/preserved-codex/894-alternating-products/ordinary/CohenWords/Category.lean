import CohenWords.Tables
import CohenWords.Decode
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

open FirstJump.Prescribed (OneGeneric native_open)
open InvariantsUniversality.JPCube (exists_prefix)

theorem decide_open {U : Set Tape} (u : IsOpen U) :
    ∀ᶠ g in residual Tape, g ∈ U ∨ ∃ k, Disjoint (PiNat.cylinder g k) U := by
  have d : Dense (U ∪ interior Uᶜ) := by
    rw [dense_iff_inter_open]
    rintro V o ⟨x,p⟩
    by_cases t : (V ∩ U).Nonempty
    · obtain ⟨y,g,e⟩ := t
      exact ⟨y,g,.inl e⟩
    have k : V ⊆ Uᶜ := fun y a b => t ⟨y,a,b⟩
    exact ⟨x,p,.inr (interior_maximal k o p)⟩
  apply mem_of_superset (residual_of_dense_open (u.union isOpen_interior) d)
  rintro x (h|h)
  · exact .inl h
  obtain ⟨n,_,e⟩ := exists_prefix isOpen_interior h 0
  exact .inr ⟨n,Set.disjoint_left.mpr (fun _ a => interior_subset (e a))⟩

theorem generic_full (A : Tape) : ∀ᶠ g in residual Tape, OneGeneric A g := by
  let U (e n : ℕ) := oracleEnumeratedLevel (denote (tapeNat A) (exprAt e)) n
  have p : ∀ᶠ g in residual Tape, ∀ e n, g ∈ U e n ∨ ∃ k, Disjoint (PiNat.cylinder g k) (U e n) :=
    eventually_countable_forall.mpr fun _ => eventually_countable_forall.mpr fun _ =>
      decide_open (oracleEnumeratedLevel_open _ _)
  filter_upwards [p] with g h f q i
  obtain ⟨c,rfl⟩ := recursiveIn_denoted _ q
  simpa only [U,exprAt_index] using h (exprIndex c) i

theorem decide_family (g : OneGeneric A G) (o : Opens A P) (i : ℕ) :
    P G i ∨ ∃ w, Fits G w ∧ ∀ y, Fits y w → ¬ P y i := by
  obtain ⟨E,s,e⟩ := o
  obtain ⟨f,t,h⟩ := native_open (s.sub (.pair (.const i) .id))
  have v (y) : y ∈ oracleEnumeratedLevel f 0 ↔ P y i := (h y).trans (e y i).symm
  rcases g f t 0 with a|⟨k,a⟩
  · exact .inl ((v G).mp a)
  obtain ⟨w,l,b⟩ := cover G k
  refine .inr ⟨w,b,fun y u q => Set.disjoint_left.mp a ?_ ((v y).mpr q)⟩
  rw [← l]
  exact PiNat.mem_cylinder_iff.mpr fun j r => tape_eq ((u j r).trans (b j r).symm)

/-- A singleton table is enough if there is no earlier tuple. The length
depends on the cylinder code so the complete search stays within budget. -/
def oneRow (X : PartTape) (j : ℕ) := Named X j.unpair.2 (depth j)
theorem single_open {F : Tape → PartTape} (h : Given A F) :
    Opens A (fun x => oneRow (F x)) :=
  h.named .right (((projR .left).sum (projL .left)).sum (.const 2))

theorem single_cost : Cheap (fun s => oneRow (data s)) := by
  intro k
  let w := Nat.pair (depth k) k.unpair.2
  have e : {s | oneRow (data s) k} = win w := by
    ext; simp only [oneRow,data,Named,win,w,Fits,Nat.unpair_pair,mem_ofPred_eq]
  rw [e,← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (by unfold credit fairTestBudget;finiteness),credit_real,← measureReal_def,win_mass]
  simp [w,one_div]

def oneForward (e : ℕ) (x : Tape) := oneRow (run e (data x))

theorem no_random (g : OneGeneric A G) (l : S ≤ₜ A ⊔ₜ G) (m : MartinLofRelative A S) : False := by
  obtain ⟨e,u⟩ := program_of_le l
  obtain ⟨J,t⟩ := select_tables [C]
    (show Opens A (oneForward e) from single_open ((given_right A).fixed e))
  obtain ⟨n,h⟩ := avoids_level t (.refl A)
    (single_open (given_right A)) single_cost m
  have q := level_open t (.refl A) (single_open ((given_join A).fixed e))
  rcases decide_family g q n with b|⟨w,y,b⟩
  · obtain ⟨d,j,s,k⟩ := b
    rw [u] at k
    exact h d j s k
  let d := Nat.pair w 0
  have z (j : ℕ) : Accepts [C] A (oneForward e) d (key n d j) ↔
      ∃ x, Fits x w ∧ oneForward e (A ⊔ₜ x) (key n d j) := by
    simp only [Accepts,scan,pack,sectionTest,Nat.unpair_pair,d,Accepted]
  obtain ⟨a,_,c⟩ := bit_cover S (d+n+2)
  have v : oneForward e (A ⊔ₜ G) (key n d a) := by
    simp only [oneForward,oneRow,u,depth,key,Nat.unpair_pair]
    exact fun i p => congrArg Bool.toNat (c i p).symm
  obtain ⟨j,r⟩ := t.2.2.2 n d ⟨a,(z a).mpr ⟨G,y,v⟩⟩
  obtain ⟨x,bx,hx⟩ := (z j).mp (t.2.1 n d j r)
  exact b x bx ⟨d,j,r,hx⟩

theorem cat_empty (A : Tape) : CatFull A [] := by
  apply (generic_full A).mono
  intro g h V S _ s u
  exact (no_random h s (ml_mono (below_l _ _) u)).elim

theorem decode_category (A : Tape) :
    ∀ᶠ G in residual Tape, decode (δ A) (δ (A ⊔ₜ G)) = [(C,δ A)] := by
  have h := decode_full A [C] (by trivial) ⟨cat_empty _,trivial⟩
  simp only [Full,Sample,bank,cuts,List.reverse_cons,List.reverse_nil,List.nil_append] at h
  exact h.mono fun _ p => p.1

end CohenWords
