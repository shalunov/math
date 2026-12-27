import IU881TaggedGrid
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
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}

variable {Φ : FieldFn M} {cost : SR M}

theorem fixed_finite (m : Nat) (a : N M) : Set.Finite {b | belowWord m a b} := by
  induction m generalizing a with
  | zero => exact Set.finite_singleton _
  | succ m ih => exact (ih (extend a 0)).union (ih (extend a 1))

theorem levels_finite (M : Model.{u}) (m : Nat) : Set.Finite {a | Level (width M m) a} := by
  apply (fixed_finite m (emptyWord M)).subset
  rintro a ⟨x,rfl⟩
  have g : Level 0 (emptyWord M) := ⟨zeroTape M,rfl⟩
  have l : InCyl x (emptyWord M) := by
    have e : emptyWord M = Cyl x 0 := cyl_eq (fun i h => (lt0 i h).elim)
    rw [e]; exact own _ _
  have t := real_leaf m g x l
  rw [zp] at t
  exact t

theorem tags_finite (M : Model.{u}) (m : Nat) : Set.Finite {a | star (width M m) a} :=
  (levels_finite M m).subset (fun _ t => t.1)

theorem finite_bind {α : Type*} {γ : Type*} {P : α → Prop} {Q : α → γ → Prop}
    (p : Set.Finite {x | P x}) (q : ∀ i, P i → Set.Finite {x | Q i x}) :
    Set.Finite {x | ∃ i, P i ∧ Q i x} := by
  suffices ∀ T : Set α, T.Finite → (∀ i ∈ T, Set.Finite {x | Q i x}) →
      Set.Finite {x | ∃ i ∈ T, Q i x} from this _ p q
  intro T h
  induction T,h using Set.Finite.induction_on with
  | empty => intro _; exact Set.finite_empty.subset (by rintro x ⟨i,t,_⟩; exact t.elim)
  | @insert a s _ _ ih =>
    intro t
    apply ((t a (.inl rfl)).union (ih (fun i p => t _ (.inr p)))).subset
    rintro x ⟨i,u,y⟩
    rcases u with rfl|u
    · exact .inl y
    exact .inr ⟨_,u,y⟩

theorem finite_dependent {α : Type*} {γ : Type*} {P : α → Prop}
    {Q : ∀ i, P i → γ → Prop}
    (p : Set.Finite {x | P x}) (q : ∀ i, ∀ u : P i, Set.Finite {x | Q i u x}) :
    Set.Finite {x | ∃ i, ∃ u : P i, Q i u x} := by
  apply (finite_bind (Q:=fun i x => ∃ u : P i, Q i u x) p ?_).subset
  · rintro x ⟨i,u,y⟩; exact ⟨i,u,u,y⟩
  intro i u
  apply (q i u).subset
  rintro x ⟨_,t⟩; exact t

theorem finite_guard {γ : Type*} {p : Prop} {Q : p → γ → Prop}
    (q : ∀ u, Set.Finite {x | Q u x}) : Set.Finite {x | ∃ u, Q u x} := by
  by_cases h : p
  · apply (q h).subset
    rintro x ⟨_,t⟩; exact t
  exact Set.finite_empty.subset (by rintro x ⟨t,_⟩; exact (h t).elim)

theorem finite_width (M : Model.{u}) (m : Nat) : Set.Finite {a | a < width M m} := by
  apply ((Set.finite_lt_nat m).image (width M)).subset
  intro a h
  obtain ⟨i,l,rfl⟩ := width_rep h
  exact ⟨i,l,rfl⟩

theorem finite_moves (β m : Nat) (k : N M) (F : FieldFn M) (a u : N M) :
    Set.Finite {y | moves β m k F a u y} := by
  unfold moves
  apply Set.Finite.union
  · apply finite_bind (finite_width M β)
    exact fun _ _ => Set.finite_singleton _
  apply Set.Finite.union
  · apply finite_dependent (Set.finite_lt_nat m)
    intro _ _
    apply finite_guard
    exact fun _ => Set.finite_singleton _
  apply finite_dependent (Set.finite_lt_nat m)
  intro _ _
  apply finite_dependent (Set.finite_lt_nat m)
  intro _ _
  apply finite_guard
  exact fun _ => Set.finite_singleton _

theorem attained (β m : Nat) (k : N M) (F : FieldFn M) :
    ∃ x, x ∈ costs β m k F ∧ Cap β m k F x := by
  have h : (costs β m k F).Finite := by
    unfold costs
    apply Set.Finite.union (Set.finite_singleton _)
    apply finite_bind (levels_finite M β)
    intro i _
    apply finite_bind (tags_finite M m)
    exact fun j _ => finite_moves _ _ _ _ i j
  obtain ⟨x,t,g⟩ := Set.Finite.exists_maximalFor id _ h ⟨0,.inl rfl⟩
  exact ⟨x,t,fun y l => (le_total y x).elim id (fun v => g l v)⟩

def spectralConstant (M : Model.{u}) (β m : Nat) := gapConstant M + factorCost M β m

theorem constant_pos (M : Model.{u}) (β m : Nat) : 0 < spectralConstant M β m := by
  have := gap_positive M
  have := factor_nn M β m
  unfold spectralConstant; grind only

def centered (β m : Nat) (k : N M) (F : FieldFn M) (cost : SR M) :=
  ∀ a u c v, Level (width M β) a → star (width M m) u →
    Level (width M β) c → star (width M m) v →
    err2 m k (F a u) (fun _ => avg m k (F c v)) ≤ spectralConstant M β m * cost

theorem tagged_bound (δ : m = 2 ∨ m = 4) (f : unitField β m k Φ)
    (w : Cap β m k Φ cost) : centered β m k Φ cost := by
  intro a u c v h p g q
  rw [variance_split (f _ _ h p).1,spectralConstant]
  have := tag_variance δ f w h p
  have := mean_transport f w h g p q
  grind only

theorem grid_uniform_gap (δ : m = 2 ∨ m = 4) (f : unitField β m k Φ) :
    ∃ x, x ∈ costs β m k Φ ∧ Cap β m k Φ x ∧ centered β m k Φ x := by
  obtain ⟨x,t,w⟩ := attained β m k Φ
  exact ⟨x,t,w,tagged_bound δ f w⟩
end IU881.Freeze.Block.Fourier
