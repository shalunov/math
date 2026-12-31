import CohenWords.MixSearch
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

def Nonmeager (w : ℕ) (S : Set Tape) :=
  ¬ ∀ᶠ y in residual Tape, Fits y w → y ∉ S

theorem nonmeager_open {S : Set Tape} (o : IsOpen S) :
    Nonmeager w S ↔ (win w ∩ S).Nonempty := by
  constructor
  · intro t
    by_contra h
    exact t (Eventually.of_forall fun _ a b => h ⟨_,a,b⟩)
  intro h t
  obtain ⟨x,⟨u,v⟩,b⟩ := (dense_of_mem_residual t).inter_open_nonempty _ ((win_open w).inter o) h
  exact b u v

theorem nonmeager_high {S : Set Tape} (s : MeasurableSet S) :
    Nonmeager w S ↔ ∃ d, win d ⊆ win w ∧ High C d (fun y => y ∈ S) := by
  constructor
  · intro h
    obtain ⟨U,o,e⟩ := s.residualEq_isOpen
    have u : (win w ∩ U).Nonempty := by
      by_contra p
      exact h (e.mono fun y l a b => p ⟨_,a,Eq.mp l b⟩)
    obtain ⟨g,a⟩ := u
    obtain ⟨d,_,b⟩ := win_inside ((win_open _).inter o) a
    exact ⟨d,b.trans inter_subset_left,e.mono fun _ r t => Eq.mpr r (b t).2⟩
  rintro ⟨d,b,t⟩ f
  have k : ∀ᶠ y in residual Tape, Fits y d → y ∈ S := t
  obtain ⟨y,u,v,e⟩ := (dense_of_mem_residual (k.and f)).inter_open_nonempty _
    (win_open d) ⟨_,fits_self d⟩
  exact e (b u) (v u)

theorem category_local {S : Set Tape} (s : MeasurableSet S)
    (h : ∀ w, ¬ High C w (fun y => y ∈ S)) : ∀ᶠ y in residual Tape, y ∉ S := by
  have t : ¬ Nonmeager 0 S :=
    fun k => by obtain ⟨d,_,u⟩ := (nonmeager_high s).mp k;exact h d u
  exact (not_not.mp t).mono (fun _ v => v (empty_fit _))

theorem nonmeager_union (S : ℕ → Set Tape) :
    Nonmeager w (⋃ i, S i) ↔ ∃ i, Nonmeager w (S i) := by
  constructor
  · intro h
    by_contra! k
    have u : ∀ i, ∀ᶠ y in residual Tape, Fits y w → y ∉ S i := fun i => not_not.mp (k i)
    exact h ((eventually_countable_forall.mpr u).mono
      (fun y l b c => by obtain ⟨i,g⟩ := mem_iUnion.mp c;exact l i b g))
  rintro ⟨i,g⟩ h
  exact g (h.mono fun y t v c => t v (mem_iUnion.mpr ⟨i,c⟩))

theorem meas_exists {p : Tape → ℕ → Prop} (s : ∀ i, MeasurableSet {x | p x i}) :
    MeasurableSet {x | ∃ i, p x i} := by
  rw [show {x | ∃ i, p x i} = ⋃ i, {x | p x i} by ext;simp]
  exact MeasurableSet.iUnion s

theorem meas_all {p : Tape → ℕ → Prop} (s : ∀ i, MeasurableSet {x | p x i}) :
    MeasurableSet {x | ∀ i, p x i} := by
  rw [show {x | ∀ i, p x i} = ⋂ i, {x | p x i} by ext;simp]
  exact MeasurableSet.iInter s

theorem nonmeager_meas (S : Set Tape) (s : MeasurableSet S) (w : ℕ) :
    MeasurableSet {x : Tape | Nonmeager w {y | x ⊔ₜ y ∈ S}} := by
  induction S,s using MeasurableSet.induction_on_open generalizing w with
  | isOpen U h =>
    have e : {x : Tape | Nonmeager w {y | x ⊔ₜ y ∈ U}} =
        ⋃ y ∈ win w, {x : Tape | x ⊔ₜ y ∈ U} := by
      ext x
      have p : IsOpen {y | x ⊔ₜ y ∈ U} :=
        h.preimage (join_continuous.comp (continuous_const.prodMk continuous_id))
      simp only [mem_ofPred_eq,nonmeager_open p,mem_iUnion]
      exact ⟨fun ⟨a,u,v⟩ => ⟨a,u,v⟩,fun ⟨a,u,v⟩ => ⟨a,u,v⟩⟩
    rw [e]
    exact (isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      h.preimage (join_continuous.comp (continuous_id.prodMk continuous_const))).measurableSet
  | compl S h ih =>
    have e (x : Tape) : Nonmeager w {y | x ⊔ₜ y ∈ Sᶜ} ↔
        ∃ d, win d ⊆ win w ∧ ¬ Nonmeager d {y | x ⊔ₜ y ∈ S} := by
      rw [nonmeager_high (S:={y | x ⊔ₜ y ∈ Sᶜ}) (h.compl.preimage
        (join_continuous.comp (continuous_const.prodMk continuous_id)).measurable)]
      simp only [Nonmeager,not_not]
      rfl
    simp_rw [e]
    apply meas_exists
    intro d
    by_cases v : win d ⊆ win w
    · simpa only [v,true_and] using (show MeasurableSet
        {x : Tape | ¬ Nonmeager d {y | x ⊔ₜ y ∈ S}} from (ih d).compl)
    simp [v]
  | iUnion S _ _ ih =>
    have e (x : Tape) : {y | x ⊔ₜ y ∈ ⋃ i, S i} = ⋃ i, {y | x ⊔ₜ y ∈ S i} := by ext;simp
    simp_rw [e,nonmeager_union]
    exact meas_exists fun i => ih i w

end CohenWords
