import IU1712Lift
/-! The two Boolean choices needed for a transfer. Their existence is
proved from the original Side, before any ground or generic is supplied. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2200000
noncomputable section
universe u
namespace IU1712.Code
open IUActualGroundForcing MixedBV.Ground ZFSet
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {r v : Cardinal.{u}} {m : Arrow} {l : Levels r}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage r
local notation "Mtx" => BooleanSimpleGraph B V
local notation "L" => ord r.ord
local notation "tag" => atOrd r.ord
local notation "N" => extension S.forcing G

variable {J : Type u}

def Accepted (l : Levels r) (m : Arrow) (A : Mtx) : Prop :=
  (mode l m).accepts false A ⊤

theorem accepted_iff (l : Levels r) (m : Arrow) (A : Mtx) (b : Bool) (a : B) :
    Accepted l m A ↔ (mode l m).accepts b A a := by cases m <;> rfl

structure Move (l : Levels r) (m : Arrow) (A : Mtx) (H : J → Mtx) (p : P) where
  q : P
  sub : q ≤ p
  slot : J
  f : V → V → B
  valid : (mode l m).sends (condition q) A (H slot) f

structure Plan (P : Type u) [Preorder P] (l : Levels r) (m : Arrow) (J : Type u) where
  hosts : J → BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)
  typed : ∀ j, Accepted l m (hosts j)
  move : ∀ A, Accepted l m A → ∀ p, Move l m A hosts p

structure Obstruction (l : Levels r) (m : Arrow) (H : J → Mtx) (p : P) where
  q : P
  sub : q ≤ p
  guest : Mtx
  typed : Accepted l m guest
  bad : ∀ t ≤ q, ∀ j f, ¬ (mode l m).sends (condition t) guest (H j) f

theorem plan_exists (h : Side P r v) (l : Levels r) (m : Arrow) (J : Type u)
    (afford : price v m ≤ #J) : Nonempty (Plan P l m J) := by
  have nt : (⊤ : B) ≠ ⊥ := fun e =>
    IU1637.condition_nonzero (Classical.choice h.inhabited) (bot_unique (le_top.trans_eq e))
  obtain ⟨H,a,k⟩ := (atMatrices l ⊤ m J).mp ((h.budgets l _ nt m J).mpr afford)
  refine ⟨H,fun j => (accepted_iff _ _ _ _ _).mpr (a j),?_⟩
  intro A hA p
  apply Classical.choice
  obtain ⟨q,hq,j,f,hf⟩ := k A ⊤ hA p le_top le_top
  exact ⟨q,hq,j,f,hf⟩

theorem obstruction_exists (h : Side P r v) (l : Levels r) (m : Arrow)
    (cheap : ¬price v m ≤ #J) (H : J → Mtx) (a : ∀ j, Accepted l m (H j)) (p : P) :
    Nonempty (Obstruction l m H p) := by
  by_contra none
  apply cheap
  apply (h.budgets l _ (IU1637.condition_nonzero p) m J).mp
  apply (atMatrices _ _ _ _).mpr
  refine ⟨H,fun j => (accepted_iff _ _ _ _ _).mp (a j),?_⟩
  intro A c ac t tp _
  obtain ⟨q,hq,qp⟩ := (lower_mem_double (principalDown P p) t).mp
    ((condition_le_iff _ _).mp tp) t le_rfl
  by_contra missing
  exact none ⟨q,qp,A,(accepted_iff _ _ _ _ _).mpr ac,fun b bq j f hf =>
    missing ⟨b,bq.trans hq,j,f,hf⟩⟩

/-- Each choice is made at the Boolean level only. The subsequent
membership requirements are indexed by that choice. -/
structure Book (P : Type u) [Preorder P] (l : Levels r) (m : Arrow) (v : Cardinal.{u})
    (J : Type u) where
  up : price v m ≤ #J → Plan P l m J
  down : ¬ price v m ≤ #J →
    ∀ H : J → BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r),
      (∀ j, Accepted l m (H j)) → ∀ p, Obstruction l m H p

theorem book_exists (h : Side P r v) (l : Levels r) (m : Arrow) (J : Type u) :
    Nonempty (Book P l m v J) :=
  ⟨fun b => Classical.choice (plan_exists h l m J b),
    fun b H a p => Classical.choice (obstruction_exists h l m b H a p)⟩

theorem hitRange (hG : Generic S.forcing G) (q : P → P) (sub : ∀ p, q p ≤ p)
    (code : S.groundSet (Set.range q) ∈ S.M) : ∃ p, S.iso (q p) ∈ G := by
  obtain ⟨t,h,p,rfl⟩ := Stage.meets hG _ code (fun p => ⟨_,sub p,p,rfl⟩)
  exact ⟨p,h⟩

end IU1712.Code
end
