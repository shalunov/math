module
public import LevelDivisionJointEvaluationExact
public import CoordinateModuloExact

@[expose] public section
universe u v w

namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical BigOperators
open InvariantsUniversality.LevelDivision InvariantsUniversality.Coordinates
noncomputable section

abbrev Labels (S : Type u) := (ℕ → S) × CantorLex
abbrev Free (S : Type u) := Labels S →₀ ℤ
abbrev Stage (S : Type u) := S × Free S

def baseIn (S : Type u) [AddCommGroup S] : S →+ Stage S := AddMonoidHom.inl _ _
def freeIn (S : Type u) [AddCommGroup S] : Free S →+ Stage S := AddMonoidHom.inr _ _
def freeOne (S : Type u) [AddCommGroup S] (y : Labels S) : Stage S := (0,Finsupp.single y 1)

def defect (S : Type u) [AddCommGroup S] (n : ℕ) : Free S →+ S :=
  assemble (fun y : Labels S => y.1 n)

/-- Lean index n is the book's positive stage n+1. -/
def nextStage (S : Type u) [AddCommGroup S] (n : ℕ) : Stage S →+ Stage S where
  toFun a := (a.1 + defect S n a.2, (n+2) • a.2)
  map_zero' := by simp
  map_add' a b := by
    apply Prod.ext
    · change a.1+b.1+defect S n (a.2+b.2) = (a.1+defect S n a.2)+(b.1+defect S n b.2)
      rw [map_add]
      abel
    · exact nsmul_add _ _ _

@[simp] theorem nextStage_base {S : Type u} [AddCommGroup S] (n : ℕ) (x : S) :
    nextStage S n (baseIn S x) = baseIn S x := by
  simp [nextStage,baseIn]

@[simp] theorem nextStage_freeOne {S : Type u} [AddCommGroup S] (n : ℕ) (y : Labels S) :
    nextStage S n (freeOne S y) = baseIn S (y.1 n) + (n+2) • freeOne S y := by
  ext <;> simp [nextStage,freeOne,baseIn,defect]

theorem nextStage_injective (S : Type u) [AddCommGroup S] (n : ℕ) :
    Function.Injective (nextStage S n) := by
  intro a b e
  have hh := congrArg Prod.snd e
  change (n+2) • a.2 = (n+2) • b.2 at hh
  have eq : a.2 = b.2 := by
    ext y
    have ee := congrArg (fun c : Free S => c y) hh
    rw [Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at ee
    exact mul_left_cancel₀ (by omega : ((n+2 : ℕ) : ℤ) ≠ 0) ee
  have h := congrArg Prod.fst e
  change a.1 + defect S n a.2 = b.1 + defect S n b.2 at h
  rw [eq] at h
  exact Prod.ext (add_right_cancel h) eq

def advanceSteps (S : Type u) [AddCommGroup S] (n : ℕ) : ℕ → Stage S →+ Stage S
  | 0 => AddMonoidHom.id _
  | k+1 => (nextStage S (n+k)).comp (advanceSteps S n k)

theorem advanceSteps_join {S : Type u} [AddCommGroup S] (n k l : ℕ) :
    (advanceSteps S (n+k) l).comp (advanceSteps S n k) = advanceSteps S n (k+l) := by
  induction l with
  | zero => simp [advanceSteps, AddMonoidHom.id_comp]
  | succ l ih =>
    rw [advanceSteps, Nat.add_succ, advanceSteps, AddMonoidHom.comp_assoc, ih, Nat.add_assoc]

theorem advanceSteps_injective (S : Type u) [AddCommGroup S] (n k : ℕ) :
    Function.Injective (advanceSteps S n k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih => exact (nextStage_injective S (n+k)).comp ih

def stageMap (S : Type u) [AddCommGroup S] (n m : ℕ) (_h : n ≤ m) : Stage S →+ Stage S :=
  advanceSteps S n (m-n)

@[simp] theorem stageMap_self {S : Type u} [AddCommGroup S] (n : ℕ) (x : Stage S) :
    stageMap S n n le_rfl x = x := by
  rw [stageMap, Nat.sub_self]
  rfl

theorem stageMap_comp {S : Type u} [AddCommGroup S] {a b c : ℕ} (h : a ≤ b) (g : b ≤ c)
    (x : Stage S) : stageMap S b c g (stageMap S a b h x) = stageMap S a c (h.trans g) x := by
  have e := congrArg (fun f : Stage S →+ Stage S => f x) (advanceSteps_join (S:=S) a (b-a) (c-b))
  have h₁ : a+(b-a)=b := by omega
  have h₂ : b-a+(c-b)=c-a := by omega
  rw [h₁,h₂] at e
  exact e

@[simp] theorem stageMap_next {S : Type u} [AddCommGroup S] (n : ℕ) (x : Stage S) :
    stageMap S n (n+1) (Nat.le_succ n) x = nextStage S n x := by
  rw [stageMap, show n+1-n=1 by omega, advanceSteps]
  rfl

theorem advanceSteps_base {S : Type u} [AddCommGroup S] (n k : ℕ) (x : S) :
    advanceSteps S n k (baseIn S x) = baseIn S x := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [advanceSteps, AddMonoidHom.comp_apply, ih, nextStage_base]

theorem stageMap_base {S : Type u} [AddCommGroup S] {n m : ℕ} (h : n ≤ m) (x : S) :
    stageMap S n m h (baseIn S x) = baseIn S x :=
  advanceSteps_base _ _ _

def freeMultiple {S : Type u} [AddCommGroup S] (m : ℕ) (a : Stage S) : Prop :=
  ∃ w : Free S, a.2 = m • w

theorem next_preserves_multiple {S : Type u} [AddCommGroup S] {m n : ℕ} {a : Stage S}
    (h : freeMultiple m a) :
    freeMultiple m (nextStage S n a) ∧ ∃ t : S, (nextStage S n a).1 = a.1 + m • t := by
  obtain ⟨w,hw⟩ := h
  constructor
  · refine ⟨(n+2) • w, ?_⟩
    change (n+2) • a.2 = _
    rw [hw,smul_comm]
  · exact ⟨defect S n w, by change a.1+defect S n a.2 = _; rw [hw,map_nsmul]⟩

theorem advance_preserves_multiple {S : Type u} [AddCommGroup S] {m : ℕ} (n k : ℕ) {a : Stage S}
    (h : freeMultiple m a) :
    freeMultiple m (advanceSteps S n k a) ∧
      ∃ t : S, (advanceSteps S n k a).1 = a.1 + m • t := by
  induction k with
  | zero => exact ⟨h,0, by simp [advanceSteps]⟩
  | succ k ih =>
    obtain ⟨hl,t,ht⟩ := ih
    obtain ⟨hr,u,hu⟩ := next_preserves_multiple (n:=n+k) hl
    refine ⟨hr,t+u,?_⟩
    rw [advanceSteps, AddMonoidHom.comp_apply, hu, ht,nsmul_add,add_assoc]

def clearStage (n m : ℕ) := m*(n+2)-1

theorem le_clearStage (n m : ℕ) (hm : 0 < m) : n ≤ clearStage n m := by
  have h := Nat.le_mul_of_pos_left (n+2) hm
  unfold clearStage
  omega

theorem stageMap_clears {S : Type u} [AddCommGroup S] (n m : ℕ) (hm : 0 < m) (x : Stage S) :
    freeMultiple m (stageMap S n (clearStage n m) (le_clearStage n m hm) x) := by
  let k := m*(n+2)-(n+2)
  have h := Nat.le_mul_of_pos_left (n+2) hm
  have he : n+k+2=m*(n+2) := by dsimp [k]; omega
  have hs : clearStage n m - n = k+1 := by dsimp [clearStage,k]; omega
  rw [stageMap,hs,advanceSteps,AddMonoidHom.comp_apply]
  exact ⟨(n+2) • (advanceSteps S n k x).2, by change (n+k+2) • _ = _; rw [he,mul_smul]⟩

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.stageMap_clears
#print axioms InvariantsUniversality.SuccessiveRoots.advance_preserves_multiple
