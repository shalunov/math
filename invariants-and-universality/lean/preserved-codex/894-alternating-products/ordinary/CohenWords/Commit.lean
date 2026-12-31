import CohenWords.Search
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

/-- Dovetail table indices and their certificates. Commitment is to the first
successful pair in this fixed enumeration. Divergence commits nothing. -/
def First (Tst : ℕ → ℕ → Prop) (i k : ℕ) :=
  Tst (Nat.pair i k.unpair.1) k.unpair.2 ∧
  ∀ j < k, ¬ Tst (Nat.pair i j.unpair.1) j.unpair.2

theorem commit_first {H : ℕ → ℕ → Prop}
    (h : Semi (tapeOracle A) (fun j => H j.unpair.1 j.unpair.2)) :
    ∃ J : ℕ → ℕ → Prop, Semi (tapeOracle A) (fun j => J j.unpair.1 j.unpair.2) ∧
      (∀ i a, J i a → H i a) ∧ (∀ i a b, J i a → J i b → a = b) ∧
      ∀ i, (∃ a, H i a) → ∃ a, J i a := by
  obtain ⟨E,d,l⟩ := h
  let J (i a : ℕ) := ∃ t, First E i (Nat.pair a t)
  have u : Check (tapeOracle A) (fun j => First E j.unpair.1 j.unpair.2) := by
    have b := d.reindex (.pair (.pair .left (projL .right)) (projR .right))
    have p := d.not.reindex (.pair (.pair (projL .left) (projL .right)) (projR .right))
    simp only [Nat.unpair_pair] at b p
    exact b.and (Check.all (F:=fun i j => ¬ E (Nat.pair i.unpair.1 j.unpair.1) j.unpair.2) .right p)
  refine ⟨J,?_,?_,?_,?_⟩
  · unfold J
    apply semi_ex
    have g := u.reindex (.pair (projL .left) (.pair (projR .left) .right))
    simp only [Nat.unpair_pair,First] at g ⊢
    exact semi_check g
  · rintro i a ⟨t,h⟩
    have p := l (Nat.pair i a)
    simp only [Nat.unpair_pair] at p
    exact p.mpr ⟨t,by simpa only [Nat.unpair_pair] using h.1⟩
  · rintro i a b ⟨t,h⟩ ⟨s,k⟩
    have e : Nat.pair a t = Nat.pair b s := le_antisymm
      (le_of_not_gt fun r => h.2 _ r k.1) (le_of_not_gt fun r => k.2 _ r h.1)
    exact (Nat.pair_eq_pair.mp e).1
  rintro i ⟨a,h⟩
  have p := l (Nat.pair i a)
  simp only [Nat.unpair_pair] at p
  obtain ⟨t,s⟩ := p.mp h
  have b : ∃ j : ℕ, E (Nat.pair i j.unpair.1) j.unpair.2 :=
    ⟨Nat.pair a t,by simpa only [Nat.unpair_pair] using s⟩
  refine ⟨(Nat.find b).unpair.1,(Nat.find b).unpair.2,?_⟩
  rw [Nat.pair_unpair]
  exact ⟨Nat.find_spec b,fun _ g => Nat.find_min b g⟩

/-- Level, rectangle and table index. -/
def key (n d j : ℕ) := Nat.pair (Nat.pair n d) j

def Selected (w : List Letter) (A : Tape) (P : Tape → ℕ → Prop) (J : ℕ → ℕ → Prop) :=
  Semi (tapeOracle A) (fun i => J i.unpair.1 i.unpair.2) ∧
  (∀ n d j, J (Nat.pair n d) j → Accepts w A P d (key n d j)) ∧
  (∀ i a b, J i a → J i b → a = b) ∧
  ∀ n d, (∃ j, Accepts w A P d (key n d j)) → ∃ j, J (Nat.pair n d) j

theorem select_tables (w : List Letter) (p : Opens A P) : ∃ J, Selected w A P J := by
  let H (i j : ℕ) := Accepts w A P i.unpair.2 (Nat.pair i j)
  have t : Semi (tapeOracle A) (fun k => H k.unpair.1 k.unpair.2) := by
    have a := (accepts_semi w p).sub (.pair (projR .left) .id)
    simpa only [H,Nat.unpair_pair,Nat.pair_unpair] using a
  obtain ⟨J,q,u,v,e⟩ := commit_first t
  refine ⟨J,q,fun n d j t => ?_,v,fun n d s => e _ ?_⟩
  · simpa only [H,Nat.unpair_pair,key] using u _ _ t
  simpa only [H,Nat.unpair_pair,key] using s

theorem Opens.avoids (p : Opens A P) (k : ∀ n, fairHaar {s | P s n} ≤ fairTestBudget n)
    (m : MartinLofRelative A S) : ∃ n, ¬ P S n := by
  obtain ⟨E,t,s⟩ := p
  obtain ⟨f,u,e⟩ := RR.Prediction.guard t (prefix_r (projR .right) (projL .right))
  have l (n : ℕ) : oracleEnumeratedLevel f n = {y | P y n} := by
    ext y
    simp only [oracleEnumeratedLevel,mem_ofPred_eq,e,Nat.unpair_pair,Encodable.encode_injective.eq_iff,s]
    constructor
    · rintro ⟨i,g,⟨p,rfl⟩,h⟩
      exact ⟨i,by change y ∈ win i;rw [win_eq];exact h,p⟩
    rintro ⟨i,g,h⟩
    exact ⟨i,_,⟨h,rfl⟩,by rw [← win_eq];exact g⟩
  obtain ⟨n,x⟩ := m f u (fun n => by rw [l];exact k n)
  rw [l] at x
  exact ⟨n,x⟩

end CohenWords
