import CohenWords.Category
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

open FirstJump.Prescribed (family_semi Compatible sectionAt)
open InvariantsUniversality.JPCube (exists_prefix)
variable {F H : Tape → PartTape}

def Functional (F : Tape → PartTape) :=
  ∀ g i a b, F g i a → F g i b → a = b

def program (X : Tape) (e : ℕ) (g : Tape) := run e (data (X ⊔ₜ g))

theorem program_given (X : Tape) (e : ℕ) : Given X (program X e) :=
  (given_join X).fixed e

theorem program_fn (X : Tape) (e : ℕ) : Functional (program X e) :=
  fun _ _ _ _ t u => evaluates_unique ((run_iff _ _ _ _).mp t) ((run_iff _ _ _ _).mp u)

theorem Functional.merge (h : Functional F) (q : Functional H) :
    Functional (fun r => merged (F r) (H r)) := by
  intro g i a b p u
  by_cases d : i%2 = 0 <;> simp only [merged,d,true_and,ne_eq,not_true_eq_false,false_and,
    or_false,false_or,not_false_eq_true] at p u
  · exact h _ _ _ _ p u
  exact q _ _ _ _ p u

def Can (F : Tape → PartTape) (w i v : ℕ) := ∃ g, Fits g w ∧ F g i v

theorem can_semi (h : Given X F) (w : ℕ) :
    Semi (tapeOracle X) (fun k => Can F w k.unpair.1 k.unpair.2) := by
  obtain ⟨E,p,t⟩ := h
  have a := (family_semi p).sub (.pair .id (.const w))
  simp only [Nat.unpair_pair] at a
  apply a.congr
  intro k
  simp only [Compatible,sectionAt,FirstJump.Prescribed.Meets,Can,t]

theorem win_inside {U : Set Tape} (o : IsOpen U) (a : G ∈ U) :
    ∃ w, Fits G w ∧ win w ⊆ U := by
  obtain ⟨k,_,c⟩ := exists_prefix o a 0
  obtain ⟨w,b,d⟩ := cover G k
  refine ⟨w,d,fun y u => c ?_⟩
  rw [← b]
  exact PiNat.mem_cylinder_iff.mpr fun i l =>
    tape_eq (((show Fits y w from u) i l).trans (d i l).symm)

/-- A dense fibre anywhere in a basic open set computes its own value. -/
theorem dense_read (u : Given X F) (h : Functional F)
    (d : win w ⊆ closure {g | F g = data Z}) : Z ≤ₜ X := by
  have b : (win w ∩ {g | F g = data Z}).Nonempty :=
    mem_closure_iff.mp (d (fits_self w)) _ (win_open w) (fits_self w)
  obtain ⟨g,c,t⟩ := b
  change F g = data Z at t
  have q (i : ℕ) : ∃ v, Can F w i v :=
    ⟨tapeNat Z i,g,c,by rw [t];rfl⟩
  obtain ⟨f,k,e⟩ := Semi.choose (P:=Can F w) (can_semi u w) q
  have r : f = tapeNat Z := by
    funext i
    obtain ⟨y,p,a⟩ := e i
    have o : IsOpen {y | F y i (f i)} := (u.read (.const i) (.const (f i))).topology 0
    obtain ⟨z,b,v⟩ := mem_closure_iff.mp (d p) _ o a
    change F z = data Z at v
    exact h z i _ _ b (by rw [v];rfl)
  rw [r] at k
  exact k

theorem fiber_small (u : Given X F) (h : Functional F) (a : ¬ Z ≤ₜ X) :
    ∀ᶠ g in residual Tape, F g ≠ data Z := by
  let S := {g | F g = data Z}
  have d : Dense (closure S)ᶜ := by
    rw [dense_iff_inter_open]
    intro U o e
    obtain ⟨g,b⟩ := e
    obtain ⟨w,_,t⟩ := win_inside o b
    by_contra c
    exact a (dense_read u h (w:=w) (fun _ l => by_contra fun v => c ⟨_,t l,v⟩))
  exact mem_of_superset (residual_of_dense_open isClosed_closure.isOpen_compl d)
    (fun _ g r => g (subset_closure r))

/-- Finite selection of distinct noncomputable outputs in a high section. -/
theorem many_values (u : Given X F) (h : Functional F) {q : Tape → Prop}
    (d : High C w q) (e : ∀ g, Fits g w → q g → ∃ z, F g = data z ∧ ¬ z ≤ₜ X)
    (N : ℕ) :
    ∃ z g : Fin N → Tape, Function.Injective z ∧
      ∀ i, Fits (g i) w ∧ q (g i) ∧ F (g i) = data (z i) ∧ ¬ z i ≤ₜ X := by
  let U := {z | ∃ g, Fits g w ∧ q g ∧ F g = data z ∧ ¬ z ≤ₜ X}
  have v : U.Infinite := by
    intro t
    have m : ∀ᶠ g in residual Tape, ∀ z ∈ U, F g ≠ data z := by
      apply (eventually_countable_ball t.countable).mpr
      rintro z ⟨_,_,_,_,l⟩
      exact fiber_small u h l
    have k : ∀ᶠ g in residual Tape, Fits g w → q g := d
    obtain ⟨g,a,b,c⟩ := (dense_of_mem_residual (k.and m)).inter_open_nonempty
      (win w) (win_open w) ⟨_,fits_self w⟩
    obtain ⟨z,y,l⟩ := e g a (b a)
    exact c z ⟨g,a,b a,y,l⟩ y
  let l := v.natEmbedding U
  choose g hg using fun i : Fin N => (l i).property
  exact ⟨fun i => l i,g,fun _ _ p => Fin.ext (l.injective (Subtype.ext p)),hg⟩

end CohenWords
