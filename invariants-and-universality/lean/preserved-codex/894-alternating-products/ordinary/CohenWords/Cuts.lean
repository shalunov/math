import FirstJump.Prescribed.Literal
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

theorem below_l (x y : Tape) : x ≤ₜ x ⊔ₜ y := (join_projects x y).1
theorem below_r (x y : Tape) : y ≤ₜ x ⊔ₜ y := (join_projects x y).2
theorem join_le (h : X ≤ₜ T) (k : Y ≤ₜ T) : X ⊔ₜ Y ≤ₜ T := join_upper h k
theorem ml_mono (h : X ≤ₜ Y) (k : MartinLofRelative Y S) : MartinLofRelative X S :=
  fun f hf => k f (recursive_oracle_mono h hf)

theorem ml_strict (k : MartinLofRelative X S) : ¬ S ≤ₜ X := by
  intro h
  let P (n m : ℕ) := ∀ i < n + 2, tapeNat S i = tapeNat m.testBit i
  have p : Semi (tapeOracle X) (fun n => P n.unpair.1 n.unpair.2) :=
    semi_check (Check.all (F:=fun n i => tapeNat S i = tapeNat n.unpair.2.testBit i)
      (ActualTotalRecursiveIn.sum .left (.const 2)) (.eq (.comp h .right) (digit_r (projR .left) .right)))
  have q (n m j : ℕ) (a : P n m) (b : P n j) :
      RR.Prediction.word n m = RR.Prediction.word n j :=
    prefix_eq fun i u => FirstJump.Prescribed.tape_eq ((a i u).symm.trans (b i u))
  obtain ⟨n,e⟩ := RR.Prediction.prediction p q k
  obtain ⟨m,_,t⟩ := bit_cover S (n+2)
  apply e n le_rfl
  refine ⟨m,fun i u => congrArg Bool.toNat (t i u).symm,?_⟩
  rw [RR.Prediction.word,prefix_eq t]
  simp [rawCylinder,prefix_length]

theorem category_strict (X : Tape) : ∀ᶠ G in residual Tape, ¬ G ≤ₜ X := by
  have h (u : Tape) : {u}ᶜ ∈ residual Tape := by
    apply residual_of_dense_open isOpen_compl_singleton
    rw [dense_iff_inter_open]
    rintro U ho ⟨v,hv⟩
    by_cases e : v = u
    · subst v
      obtain ⟨n,_,t⟩ := InvariantsUniversality.JPCube.exists_prefix ho hv 0
      let w : Tape := Function.update u n (!(u n))
      refine ⟨w,t (PiNat.mem_cylinder_iff.mpr fun i hi => ?_),?_⟩
      · simp [w,Function.update_of_ne (ne_of_lt hi)]
      intro d
      have a : w = u := d
      have v := congrFun a n
      simp [w] at v
    exact ⟨v,hv,e⟩
  have t := (countable_bInter_mem (l:=residual Tape) (s:=fun u _ => {u}ᶜ)
    (actualTapeReducesTo_countable X)).mpr (fun i _ => h i)
  exact mem_of_superset t fun G hg g => (mem_iInter₂.mp hg G g) rfl

def Le (x y : D) := ∃ X Y, δ X = x ∧ δ Y = y ∧ X ≤ₜ Y
local infix:50 " ≤ᴅ " => Le
theorem le_iff : δ X ≤ᴅ δ Y ↔ X ≤ₜ Y := by
  constructor
  · rintro ⟨P,Q,h,k,u⟩
    exact (((actualDegree_eq_iff _ _).mp h).2.trans u).trans ((actualDegree_eq_iff _ _).mp k).1
  exact fun h => ⟨_,_,rfl,rfl,h⟩
theorem antisymm {x y : D} (u : x ≤ᴅ y) (v : y ≤ᴅ x) : x = y := by
  obtain ⟨X,Y,rfl,rfl,h⟩ := u
  exact (actualDegree_eq_iff X Y).mpr ⟨h,le_iff.mp v⟩

def Base (a x v : D) := a ≤ᴅ v ∧ ∃ V S, δ V = v ∧ MartinLofRelative V S ∧ δ (V ⊔ₜ S) = x
def Has (a x : D) := ∃ v, Base a x v

/-- The two target predicates of Theorem 3.1. B is the join of A with the earlier tuple. -/
def CatEnd (A B G : Tape) := ∀ V S : Tape, V ≤ₜ B ⊔ₜ G → S ≤ₜ B ⊔ₜ G →
    MartinLofRelative (A ⊔ₜ V) S → V ⊔ₜ S ≤ₜ B
def Recover (A X Z T : Tape) := ∀ V S : Tape, V ≤ₜ X ⊔ₜ T → S ≤ₜ X ⊔ₜ T →
    MartinLofRelative (A ⊔ₜ V) S → Z ≤ₜ A ⊔ₜ V ⊔ₜ S → Z ≤ₜ A ⊔ₜ V
def MixEnd (A B G T : Tape) :=
  ∀ Z : Tape, Z ≤ₜ B ⊔ₜ G → ¬ Z ≤ₜ B → Recover A (B ⊔ₜ G) Z T

theorem cat_bound {w : D} (h : CatEnd A B G) (l : w ≤ᴅ δ (B ⊔ₜ G)) (u : Has (δ A) w) :
    w ≤ᴅ δ B := by
  obtain ⟨v,a,V,S,rfl,m,rfl⟩ := u
  have b := le_iff.mp l
  exact le_iff.mpr (h V S ((below_l _ _).trans b) ((below_r _ _).trans b)
    (ml_mono (join_le (le_iff.mp a) (.refl _)) m))

theorem no_base (h : CatEnd A B G) (s : ¬ G ≤ₜ B) : ¬ Has (δ A) (δ (B ⊔ₜ G)) :=
  fun u => s ((below_r _ _).trans (le_iff.mp (cat_bound h (le_iff.mpr (.refl _)) u)))

theorem qualifies (h : A ≤ₜ X) (m : MartinLofRelative X T) :
    Base (δ A) (δ (X ⊔ₜ T)) (δ X) := ⟨le_iff.mpr h,X,T,rfl,m,rfl⟩

theorem least_of_recover (h : Recover A X X T) {v : D} (q : Base (δ A) (δ (X ⊔ₜ T)) v) :
    δ X ≤ᴅ v := by
  obtain ⟨a,V,S,rfl,m,e⟩ := q
  obtain ⟨u,w⟩ := (actualDegree_eq_iff _ _).mp e
  have k := join_le (le_iff.mp a) (ActualTuringLe.refl V)
  have t := h V S ((below_l _ _).trans u) ((below_r _ _).trans u) (ml_mono k m)
    (((below_l _ _).trans w).trans (join_le ((below_r A V).trans (below_l _ _)) (below_r _ _)))
  exact le_iff.mpr (t.trans k)

end CohenWords
