import IU881GridGap
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus

variable {x₁ y₁ : SR M}

theorem from_pos (h : 0 ≤ x₁) : embed x₁.pos = x₁ := by
  have e := rad_square h
  rw [rad,← embed_mul,root_exact] at e
  exact e

theorem embed_le {u v : NN M} : embed u ≤ embed v ↔ u ≤ v := by
  change u+0 ≤ v+0 ↔ _
  rw [add_zero,add_zero]

theorem from_order (h : 0 ≤ x₁) (g : 0 ≤ y₁) :
    M.sub x₁.pos.v y₁.pos.v ↔ x₁ ≤ y₁ := by
  change x₁.pos ≤ y₁.pos ↔ _
  rw [← embed_le,from_pos h,from_pos g]

theorem from_prod (h : 0 ≤ x₁) (g : 0 ≤ y₁) :
    CutMul M x₁.pos.v y₁.pos.v = (x₁*y₁).pos.v := by
  have e : embed (x₁.pos*y₁.pos) = x₁*y₁ := by rw [embed_mul,from_pos h,from_pos g]
  exact congrArg (fun t => t.pos.v) e

theorem from_sum (h : 0 ≤ x₁) (g : 0 ≤ y₁) :
    CutAdd M x₁.pos.v y₁.pos.v = (x₁+y₁).pos.v := by
  have e : embed (x₁.pos+y₁.pos) = x₁+y₁ := by rw [embed_add,from_pos h,from_pos g]
  exact congrArg (fun t => t.pos.v) e

theorem from_unit (h : 0 ≤ x₁) (g : x₁ ≤ 1) : inUnit M x₁.pos.v :=
  ⟨x₁.pos.ok,(from_order h (show (0 : SR M) ≤ 1 from zero_le_one)).mpr g⟩

theorem from_square (h : 0 ≤ x₁) (g : 0 ≤ y₁) :
    squareChange M x₁.pos.v y₁.pos.v = ((x₁-y₁)*(x₁-y₁)).pos.v := by
  have s (u v : NN M) (e : u ≤ v) :
      squareCut M (slackCut M u.v v.v) =
        ((embed u-embed v)*(embed u-embed v)).pos.v := by
    let w := nnDiff v u e
    have t : embed w + embed u = embed v := by
      rw [← embed_add]; exact congrArg embed (NN.ext (finite_slack e))
    have b : embed (w*w) = (embed u-embed v)*(embed u-embed v) := by
      rw [embed_mul,← t]; grind only
    exact congrArg (fun z => z.pos.v) b
  unfold squareChange separationCut
  split
  · rename_i t
    rw [s x₁.pos y₁.pos t,from_pos h,from_pos g]
  rename_i t
  have l := (le_total x₁.pos y₁.pos).resolve_left t
  rw [s y₁.pos x₁.pos l,from_pos h,from_pos g,
    show (y₁-x₁)*(y₁-x₁) = (x₁-y₁)*(x₁-y₁) from by grind only]

theorem twice_from (h : 0 ≤ x₁) :
    twiceCut M x₁.pos.v = (2*x₁).pos.v := by
  rw [twiceCut,from_sum h h,show x₁+x₁=2*x₁ from by grind only]

theorem factor_iterations (M : Model.{u}) (m : Nat) :
    stepCost M (CutOne M) m = (iterCost M m).pos.v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [stepCost,ih]
    have h := iter_nonneg M m
    change twiceCut M (CutAdd M (1 : SR M).pos.v _) = _
    rw [from_sum zero_le_one h,twice_from (add_nonneg zero_le_one h)]; rfl

def factorCost (M : Model.{u}) (b m : Nat) := 2*(iterCost M b + iterCost M (m+1))

theorem factor_nn (M : Model.{u}) (b m : Nat) : 0 ≤ factorCost M b m := by
  have := iter_nonneg M b; have := iter_nonneg M (m+1)
  unfold factorCost; grind only

theorem factor_cut (M : Model.{u}) (b m : Nat) :
    finiteConstant M b m = (factorCost M b m).pos.v := by
  have h := iter_nonneg M b
  have g := iter_nonneg M (m+1)
  rw [finiteConstant,factor_iterations,factor_iterations,from_sum h g,twice_from (add_nonneg h g)]
  rfl

open IU821FO (Level)
variable {u v : N M} {β : Nat}

theorem finite_mean_bound (w : 0 ≤ x₁) (f : N M → N M → SR M)
    (p : ∀ a u, Level (width M β) a → star (width M m) u → 0 ≤ f a u ∧ f a u ≤ 1)
    (pref : ∀ a c u, Level (width M β) a → Level (width M β) c → star (width M m) u →
      prefixStep (width M β) a c → (f c u-f a u)*(f c u-f a u) ≤ x₁)
    (tag : ∀ a u v, Level (width M β) a → star (width M m) u → star (width M m) v →
      tagStep (width M m) u v → (f a v-f a u)*(f a v-f a u) ≤ x₁)
    (h : Level (width M β) a) (g : Level (width M β) c)
    (s : star (width M m) u) (t : star (width M m) v) :
    (f a u-f c v)*(f a u-f c v) ≤ x₁ * factorCost M β m := by
  have d := finite_factor_bound x₁.pos.ok (fun a u => (f a u).pos.v)
    (fun _ _ l r => from_unit (p _ _ l r).1 (p _ _ l r).2)
    (fun i j z l r q e => by
      rw [from_square (p _ _ r q).1 (p _ _ l q).1,from_order (mul_self_nonneg _) w]
      exact pref i j z l r q e)
    (fun i j z l r q e => by
      rw [from_square (p _ _ l q).1 (p _ _ l r).1,from_order (mul_self_nonneg _) w]
      exact tag i j z l r q e) h g s t
  rw [from_square (p _ _ h s).1 (p _ _ g t).1,factor_cut,from_prod w (factor_nn _ _ _),
    from_order (mul_self_nonneg _) (mul_nonneg w (factor_nn _ _ _))] at d
  exact d
end IU881.Freeze.Block.Fourier
