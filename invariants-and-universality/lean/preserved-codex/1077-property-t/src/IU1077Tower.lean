import IU1077Transport

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Subgroup Function

structure Tower (G : Type) [Group G] where
  N : ℕ → Subgroup G
  normal : ∀ i, (N i).Normal
  mono : Monotone N

namespace Tower
variable {G : Type} [Group G] (A : Tower G)

instance stageNormal (n : ℕ) : (A.N n).Normal := A.normal n

def total : Subgroup G where
  carrier := {g | ∃ n, g ∈ A.N n}
  one_mem' := ⟨0,one_mem _⟩
  mul_mem' := by
    rintro g h ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨max i j,mul_mem (A.mono (le_max_left i j) hi) (A.mono (le_max_right i j) hj)⟩
  inv_mem' := by
    rintro g ⟨i,hi⟩
    exact ⟨i,inv_mem hi⟩

instance totalNormal : A.total.Normal where
  conj_mem := by
    rintro g ⟨i,hi⟩ h
    exact ⟨i,(A.normal i).conj_mem _ hi _⟩

abbrev Stage (n : ℕ) := G ⧸ A.N n
abbrev Limit := G ⧸ A.total
abbrev atStage (n : ℕ) : G →* A.Stage n := QuotientGroup.mk' _
abbrev toLimit : G →* A.Limit := QuotientGroup.mk' _

def push {i j : ℕ} (h : i ≤ j) : A.Stage i →* A.Stage j :=
  QuotientGroup.map _ _ (MonoidHom.id G) (A.mono h)

def finish (i : ℕ) : A.Stage i →* A.Limit :=
  QuotientGroup.map _ _ (MonoidHom.id G) (fun _ hx => ⟨i,hx⟩)

@[simp] theorem push_at {i j : ℕ} (h : i ≤ j) (g : G) :
    A.push h (A.atStage i g) = A.atStage j g := rfl
@[simp] theorem finish_at (i : ℕ) (g : G) :
    A.finish i (A.atStage i g) = A.toLimit g := rfl

theorem push_onto {i j : ℕ} (h : i ≤ j) : Surjective (A.push h) := by
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (A.N j) x
  exact ⟨A.atStage i g,rfl⟩

theorem finish_onto (i : ℕ) : Surjective (A.finish i) := by
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective A.total x
  exact ⟨A.atStage i g,rfl⟩

theorem eventually_eq {g h : G} :
    A.toLimit g = A.toLimit h ↔ ∃ i, A.atStage i g = A.atStage i h := by
  change (QuotientGroup.mk g : G ⧸ A.total) = QuotientGroup.mk h ↔
    ∃ i, (QuotientGroup.mk g : G ⧸ A.N i) = QuotientGroup.mk h
  simp only [QuotientGroup.eq]
  rfl

theorem finish_eq {i : ℕ} {x y : A.Stage i} :
    A.finish i x = A.finish i y ↔
      ∃ j, ∃ h : i ≤ j, A.push h x = A.push h y := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (A.N i) x
  obtain ⟨l,rfl⟩ := QuotientGroup.mk'_surjective (A.N i) y
  change A.toLimit g = A.toLimit l ↔ ∃ j, ∃ _ : i ≤ j, A.atStage j g = A.atStage j l
  rw [eventually_eq]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨max i j,le_max_left _ _,congrArg (A.push (le_max_right i j)) hj⟩
  rintro ⟨j,_,hj⟩
  exact ⟨j,hj⟩

theorem universal {H : Type} [Group H] (f : ∀ i, A.Stage i →* H)
    (hf : ∀ i j (h : i ≤ j) x, f j (A.push h x) = f i x) :
    ∃! q : A.Limit →* H, ∀ i x, q (A.finish i x) = f i x := by
  have hc : A.total ≤ ((f 0).comp (A.atStage 0)).ker := by
    rintro g ⟨i,hi⟩
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,← hf _ i (Nat.zero_le i),push_at]
    have h : A.atStage i g = 1 := (QuotientGroup.eq_one_iff _).mpr hi
    rw [h,map_one]
  let q := QuotientGroup.lift A.total ((f 0).comp (A.atStage 0)) hc
  have hq (i : ℕ) (x : A.Stage i) : q (A.finish i x) = f i x := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (A.N i) x
    exact (hf 0 i (Nat.zero_le i) (A.atStage 0 g)).symm
  refine ⟨q,hq,fun q' hq' => ?_⟩
  apply MonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := A.finish_onto 0 x
  rw [hq',hq]

theorem transport (h : Kazhdan G) : Kazhdan A.Limit :=
  kazhdan_quotient A.toLimit (QuotientGroup.mk'_surjective _) h

/-- Preservation of a finite test at each *next* step suffices for that
test in the limit. The sets need only grow on the common source G. -/
theorem keep {B : ℕ → Set G} (hb : Monotone B)
    (step : ∀ i, Set.InjOn (A.push (Nat.le_succ i)) (A.atStage i '' B i))
    (i : ℕ) : Set.InjOn (A.finish i) (A.atStage i '' B i) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
  obtain ⟨j,hj,h⟩ := A.finish_eq.mp he
  change A.atStage j u = A.atStage j v at h
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    exact ih (step k ⟨u,hb hk hu,rfl⟩ ⟨v,hb hk hv,rfl⟩ h)

end Tower
end
end IU1077
