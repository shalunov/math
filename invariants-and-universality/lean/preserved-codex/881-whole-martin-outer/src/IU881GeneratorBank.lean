import IU881SquareTransport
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
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}
variable {Φ : N M → Real M → M.obj}
variable {s₁ s₂ s₃ s₄ δ ε : SR M} {Ψ : N M → Real M → M.obj}

abbrev Arrow (M : Model.{u}) (β m : Nat) := N M × Motion (width M β) m × N M
def arrows (M : Model.{u}) (β m : Nat) : Set (Arrow M β m) :=
  {a | star (width M m) a.1 ∧ elementary a.2.1 a.1 a.2.2}

theorem finite_arrows (M : Model.{u}) (β m : Nat) (g : 0 < width M m) :
    (arrows M β m).Finite := by
  let L := width M β
  let f (u : N M) (x : Arrow M β m) :=
    (∃ n, n < L ∧ x = (u,prefixFlip L n g,u)) ∨
    (∃ r, ∃ p : r < m, x = (u,transMotion L p,u)) ∨
    ∃ r, ∃ p : r < m, ∃ s, ∃ q : s < m, ∃ e : r ≠ s, x = (u,skewMotion L p q e,labels m r s u)
  have b (u : N M) : Set.Finite {x | f u x} := by
    unfold f
    apply Set.Finite.union
    · apply finite_bind (finite_width M β); exact fun _ _ => Set.finite_singleton _
    apply Set.Finite.union
    · apply finite_dependent (Set.finite_lt_nat m); exact fun _ _ => Set.finite_singleton _
    apply finite_dependent (Set.finite_lt_nat m)
    intro _ _
    apply finite_dependent (Set.finite_lt_nat m)
    intro _ _
    apply finite_guard; exact fun _ => Set.finite_singleton _
  apply (finite_bind (Q:=f) (tags_finite M m) (fun u _ => b u)).subset
  rintro ⟨u,T,v⟩ ⟨t,y⟩
  refine ⟨_,t,?_⟩
  change elementary T u v at y
  rcases y with ⟨n,a,e,rfl⟩|⟨r,p,rfl,rfl⟩|⟨r,p,s,q,e,rfl,rfl⟩
  · exact .inl ⟨n,a,Prod.ext rfl (Prod.ext e rfl)⟩
  · exact .inr (.inl ⟨r,p,rfl⟩)
  exact .inr (.inr ⟨r,p,s,q,e,rfl⟩)

def arrowPrice (Φ : N M → Real M → M.obj) (i : Arrow M β m) (x : Real M) :=
  squareChange M (Φ i.1 x) (Φ i.2.2 (i.2.1.go x))

theorem arrow_unit (d : NativeFair M μ) (h : within m Φ) {i : Arrow M β m} (x : i ∈ arrows M β m) :
    UnitRail M (arrowPrice Φ i) :=
  (h _ x.1).change (action_unit d i.2.1 (h _ (acts_star x.2 x.1)))

theorem max_expense (μ : M.obj) (β : Nat) (g : 0 < width M m) (Φ : N M → Real M → M.obj) :
    ∃ z, expense M μ β m Φ z ∧ ∀ y, expense M μ β m Φ y → y ≤ z := by
  have t : Set.Finite {y | expense M μ β m Φ y} := by
    let J (a : N M) (y : SR M) :=
      ∃ i ∈ arrows M β m, y = integ M μ (arrowPrice Φ i) (inputCell M a)
    have s := finite_bind (Q:=J) (levels_finite M β) (fun _ _ =>
      finite_bind (finite_arrows M β m g) (fun _ _ => Set.finite_singleton _))
    apply ((Set.finite_singleton (0 : SR M)).union s).subset
    rintro _ (rfl|⟨a,u,v,p,w,T,e,rfl⟩)
    · exact .inl rfl
    exact .inr ⟨a,p,(u,T,v),⟨w,e⟩,rfl⟩
  obtain ⟨x,h,b⟩ := Set.Finite.exists_maximalFor id _ t ⟨0,.inl rfl⟩
  exact ⟨x,h,fun y p => (le_total y x).elim id (fun j => b p j)⟩

theorem expense_shift (d : NativeFair M μ) (h : within m Φ) (g : within m Ψ)
    (a : aligned M μ m (S n) Φ Ψ) (b : ∀ y, expense M μ β m Φ y → y ≤ δ)
    (u : expense M μ β m Ψ ε) : ε ≤ δ + 5 * density n := by
  have t := step_nonnegative n
  rcases u with rfl|⟨x,v,w,p,q,T,e,rfl⟩
  · have := b _ (.inl rfl); grind only
  have j := acts_star e q
  have y := b _ (.inr ⟨x,v,w,p,q,T,e,rfl⟩)
  have f := step_nonnegative (S n)
  have r := err_shift d (g _ q) (action_unit d T (g _ j)) (h _ q) (action_unit d T (h _ j))
    (show M.mem (inputCell M x) (ActualBorel M) from native_borel_cylinder _ _)
    (a _ q).swap ((a _ j).swap.act d T) f f
  have := finer n
  grind only

theorem center_shift (d : NativeFair M μ) (h : within m Φ) (g : within m Ψ)
    (t : aligned M μ m (S n) Φ Ψ) (_w : Level (width M β) a) (p : star (width M m) u)
    (y : Level (width M β) c) (q : star (width M m) v) :
    tapeErr M μ (inputCell M a) (Φ u) (constantRail M (meanName M μ (width M β) c (Φ v))) ≤
      tapeErr M μ (inputCell M a) (Ψ u) (constantRail M (meanName M μ (width M β) c (Ψ v))) +
        (3 + 4*period (width M β)) * density n := by
  have j := step_nonnegative (S n)
  have b := period_pos (width M β)
  have e := mul_le_mul_of_nonneg_left (finer n) b.le
  have r := err_shift d (h _ p) (fixed_unit (mean_in_unit d (h _ q) y)) (g _ p)
    (fixed_unit (mean_in_unit d (g _ q) y))
    (show M.mem (inputCell M a) (ActualBorel M) from native_borel_cylinder _ _)
    (t _ p) (near_mean d (h _ q) (g _ q) y (t _ q)) j
    (mul_nonneg (by grind only) j)
  have := finer n
  grind only
end IU881.Freeze.Block.Fourier
