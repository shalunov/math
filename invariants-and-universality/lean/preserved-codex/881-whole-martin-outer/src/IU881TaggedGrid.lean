import IU881FactorMeans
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
open IU821FO (Level extend)
variable {β r s : Nat} {u v : N M}

theorem width_lt {r s : Nat} (h : r < s) : width M r < width M s := by
  induction s generalizing r with
  | zero => omega
  | succ s ih =>
    cases r with
    | zero => exact positiveWidth M _
    | succ r => exact ss.mpr (ih (Nat.lt_of_succ_lt_succ h))
theorem width_ne {r s : Nat} (h : r ≠ s) : width M r ≠ width M s := by
  rcases Nat.lt_or_gt_of_ne h with l|l
  · exact ne_of_lt (width_lt l)
  exact Ne.symm (ne_of_lt (width_lt l))
theorem width_rep (h : a < width M m) : ∃ i, i < m ∧ a = width M i := by
  induction m with
  | zero => exact (lt0 _ h).elim
  | succ m ih =>
    rcases ltS.mp h with t|t
    · exact ⟨m,Nat.lt_succ_self _,t⟩
    obtain ⟨i,l,rfl⟩ := ih t
    exact ⟨i,by omega,rfl⟩

def labels (m r s : Nat) (u : N M) := tagMap (width M m) (width M r) (width M s) u

theorem label_valid (p : r < m) (q : s < m) (e : r ≠ s) (h : star (width M m) u) :
    star (width M m) (labels m r s u) :=
  tag_star (width_lt p) (width_lt q) (width_ne e) h
theorem label_involution (p : r < m) (q : s < m) (e : r ≠ s) (h : star (width M m) u) :
    labels m r s (labels m r s u) = u :=
  tag_inverse (width_lt p) (width_lt q) (width_ne e) h.1

abbrev FieldFn (M : Model.{u}) := N M → N M → N M → SR M

def unitField (β m : Nat) (k : N M) (F : FieldFn M) :=
  ∀ a u, Level (width M β) a → star (width M m) u →
    RC (F a u) ∧ ∀ x, grid m k x → 0 ≤ F a u x ∧ F a u x ≤ 1

def moves (β m : Nat) (k : N M) (F : FieldFn M) (a u : N M) (y : SR M) :=
  (∃ n, n < width M β ∧ y = err2 m k (F a u) (F (prefixCode (width M β) n a) u)) ∨
  (∃ r, ∃ p : r < m, ∃ l : (1 : N M) < pow k, y =
    err2 m k (F a u) (shifted (translatePerm p l) (F a u))) ∨
  (∃ r, ∃ p : r < m, ∃ s, ∃ q : s < m, ∃ e : r ≠ s, y =
    err2 m k (F a u) (shifted (shearPerm k p q e) (F a (labels m r s u))))

def costs (β m : Nat) (k : N M) (F : FieldFn M) : Set (SR M) :=
  {y | y = 0 ∨ ∃ a, Level (width M β) a ∧ ∃ u, star (width M m) u ∧ moves β m k F a u y}

def Cap (β m : Nat) (k : N M) (F : FieldFn M) (x : SR M) :=
  ∀ y, y ∈ costs β m k F → y ≤ x

variable {Φ : FieldFn M} {cost : SR M}

theorem Cap.nn (w : Cap β m k Φ cost) : 0 ≤ cost := w 0 (.inl rfl)

theorem Cap.step (w : Cap β m k Φ cost) (h : Level (width M β) a) (g : star (width M m) u)
    {y : SR M} (e : moves β m k Φ a u y) : y ≤ cost :=
  w _ (.inr ⟨a,h,u,g,e⟩)

theorem tag_directions (c : 2 ≤ m) (f : unitField β m k Φ) (w : Cap β m k Φ cost)
    (h : Level (width M β) a) (g : star (width M m) u) :
    directional m k c (Φ a u) cost := by
  intro s q l
  let r := mate s
  have p := mate_lt c s
  have e := Ne.symm (mate_ne s)
  have t := label_valid q p e g
  refine ⟨w.step h g (.inr (.inl ⟨s,q,l,rfl⟩)),Φ a (labels m s r u),
    (f _ _ h t).1,w.step h g (.inr (.inr ⟨s,q,r,p,e,rfl⟩)),?_⟩
  apply w.step h t
  refine .inr (.inr ⟨s,q,r,p,e,?_⟩)
  rw [label_involution q p e g]

theorem tag_variance (c : m = 2 ∨ m = 4) (f : unitField β m k Φ) (w : Cap β m k Φ cost)
    (h : Level (width M β) a) (g : star (width M m) u) :
    variance m k (Φ a u) ≤ gapConstant M * cost := by
  have p : 2 ≤ m := by omega
  have y := tag_directions p f w h g
  rcases c with rfl|rfl
  · exact finite_gap (i':=0) (j':=1) p (by omega) (by omega) (by intros; omega)
      (f _ _ h g).1 w.nn y
  exact finite_gap (i':=2) (j':=3) p (by omega) (by omega) (by intros; omega)
    (f _ _ h g).1 w.nn y

theorem avg_unit (f : unitField β m k Φ) (h : Level (width M β) a) (g : star (width M m) u) :
    0 ≤ avg m k (Φ a u) ∧ avg m k (Φ a u) ≤ 1 := by
  obtain ⟨j,v⟩ := f _ _ h g
  exact ⟨(avg_const m k 0).symm.le.trans (avg_mono RC.zero j fun i e => (v i e).1),
    (avg_mono j (RC.const _) (fun i e => (v i e).2)).trans (avg_const m k 1).le⟩

theorem mean_transport (f : unitField β m k Φ) (w : Cap β m k Φ cost)
    (h : Level (width M β) a) (g : Level (width M β) c)
    (p : star (width M m) u) (q : star (width M m) v) :
    (avg m k (Φ a u)-avg m k (Φ c v))*(avg m k (Φ a u)-avg m k (Φ c v)) ≤
      cost * factorCost M β m := by
  apply finite_mean_bound w.nn (fun a u => avg m k (Φ a u)) (fun _ _ => avg_unit f) _ _ h g p q
  · intro i j x l r t e
    rcases e with rfl|⟨n,y,rfl⟩
    · have := w.nn; grind only
    have z := (err_jensen (f _ _ l t).1 (f _ _ r t).1 m k).trans (w.step l t (.inl ⟨n,y,rfl⟩))
    grind only
  intro i x y l r t e
  rcases e with rfl|⟨b,c,h₁,h₂,d,rfl⟩
  · have := w.nn; grind only
  obtain ⟨b,hb,rfl⟩ := width_rep h₁
  obtain ⟨c,hc,rfl⟩ := width_rep h₂
  have ne : b ≠ c := fun h => d (congrArg (width M) h)
  let P := shearPerm k hb hc ne
  have j := (f _ _ l t).1
  have z := (err_jensen (f _ _ l r).1 (shiftedC P j) m k).trans
    (w.step l r (.inr (.inr ⟨b,hb,c,hc,ne,rfl⟩)))
  have eq : avg m k (shifted P (Φ i (labels m b c x))) =
      avg m k (Φ i (labels m b c x)) := avg_perm P.inv j
  unfold labels at eq
  rw [eq] at z
  grind only
end IU881.Freeze.Block.Fourier
