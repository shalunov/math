import IU881CylinderAverage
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

def tapeErr (M : Model.{u}) (μ E : M.obj) (P Q : Real M → M.obj) :=
  integ M μ (fun x => squareChange M (P x) (Q x)) E

theorem cv_square (p : inUnit M X) (q : inUnit M Y) :
    cutVal M (squareChange M X Y) = (cutVal M X - cutVal M Y)*(cutVal M X - cutVal M Y) := by
  have t := from_square (cutVal_nonnegative X) (cutVal_nonnegative Y)
  rw [cv_raw p,cv_raw q] at t
  rw [t,cutVal,asNN_v,from_pos (mul_self_nonneg _)]

theorem tape_err_avg {J K : N M → SR M}
    (p : UnitRail M P) (q : UnitRail M Q) (h : NativeFair M μ)
    (e : Level l a) (f : RC J) (g : RC K)
    (t : ∀ x : Real M, Cyl x l = a → cutVal M (P x) = J (rows l m k x))
    (s : ∀ x : Real M, Cyl x l = a → cutVal M (Q x) = K (rows l m k x)) :
    tapeErr M μ (inputCell M a) P Q = density l * err2 m k J K := by
  apply prefix_average (p.change q) h e ((f.sub g).mul (f.sub g))
  intro x u
  rw [cv_square ⟨p.r.cut _,p.b _⟩ ⟨q.r.cut _,q.b _⟩,t _ u,s _ u]

def within (m : Nat) (Φ : N M → Real M → M.obj) :=
  ∀ u, star (width M m) u → UnitRail M (Φ u)

def resolved (β m : Nat) (k : N M) (Φ : N M → Real M → M.obj) :=
  ∀ u, star (width M m) u → ∀ x y : Real M, Cyl x (start (width M β) m k) =
    Cyl y (start (width M β) m k) → Φ u x = Φ u y

def sample (l : N M) (m : Nat) (k : N M) (Φ : N M → Real M → M.obj) : FieldFn M :=
  fun a u b => cutVal M (Φ u (representative l m k a b))

theorem sample_code (h : within m Φ) (g : star (width M m) u) (l k a : N M) :
    RC (sample l m k Φ a u) :=
  fun _ _ _ v => cutValV ((h _ g).r.code
    (IU821FO.unwordD (gridWordV _ _ (Num.const _) (Num.const _) v)))

theorem sampled (h : within m Φ) (β : Nat) (k : N M) :
    unitField β m k (sample (width M β) m k Φ) := by
  intro a u _ g
  exact ⟨sample_code h g _ _ _,fun _ _ => ⟨cutVal_nonnegative _,
    cv_unit ⟨(h _ g).r.cut _,(h _ g).b _⟩⟩⟩

theorem sample_read (p : resolved β m k Φ) (g : star (width M m) u)
    (x : Real M) (e : Cyl x (width M β) = a) :
    cutVal M (Φ u x) = sample (width M β) m k Φ a u (rows (width M β) m k x) := by
  subst a
  apply congrArg (cutVal M)
  apply p _ g
  exact ((rows_prefix _ _ _ _ _).mpr (rep_proj ⟨x,rfl⟩ (rows_mem _ _ _ _))).symm

def meanName (M : Model.{u}) (μ : M.obj) (l : N M) (a : N M) (P : Real M → M.obj) :=
  period l * integ M μ P (inputCell M a)
theorem sample_mean (h : within m Φ) (p : resolved β m k Φ) (d : NativeFair M μ)
    (g : star (width M m) u) (e : Level (width M β) a) :
    meanName M μ (width M β) a (Φ u) = avg m k (sample (width M β) m k Φ a u) := by
  rw [meanName,prefix_average (h _ g) d e (sample_code h g _ _ _) (sample_read p g),
    ← mul_assoc,density_inverse]
  grind only

theorem mean_in_unit (d : NativeFair M μ) (p : UnitRail M P) (e : Level l a) :
    0 ≤ meanName M μ l a P ∧ meanName M μ l a P ≤ 1 := by
  have t := native_borel_cylinder (lo a) (unword a)
  have v := rail_dom p (prob_finite_cut d.1) t
  have g : integ M μ P (inputCell M a) ≤ cutVal M (IU823FO.read M μ (inputCell M a)) :=
    (cv_le ((integral_add p d).unit t) ((raw_add d).unit t)).mpr v
  rw [prefix_density d e] at g
  exact ⟨mul_nonneg (period_pos _).le (cutVal_nonnegative _),
    (mul_le_mul_of_nonneg_left g (period_pos _).le).trans (density_inverse _).le⟩

def constantRail (M : Model.{u}) (c : SR M) (_ : Real M) := c.pos.v

theorem fixed_unit {c : SR M} (g : 0 ≤ c ∧ c ≤ 1) : UnitRail M (constantRail M c) :=
  ⟨fixedRails c.pos.ok,fun _ => (from_unit g.1 g.2).2⟩

theorem constant_value {c : SR M} (g : 0 ≤ c) (x : Real M) : cutVal M (constantRail M c x) = c := by
  rw [constantRail,cutVal,asNN_v,from_pos g]
end IU881.Freeze.Block.Fourier
