import IU881TapeAverage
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

def action (T : Motion l m) (Q : Real M → M.obj) : Real M → M.obj := fun z => Q (T.go z)
theorem action_unit (h : NativeFair M μ) (T : Motion l m) (q : UnitRail M Q) :
    UnitRail M (action T Q) := ⟨T.rails h q.r,fun _ => q.b _⟩

def transMotion (l : N M) (p : r < m) : Motion l m :=
  translation l (l +ₘ width M r) (llt (zle _) (width_lt p)) (b:=0) (.inl rfl)
def skewMotion (l : N M) (p : r < m) (q : s < m) (e : r ≠ s) : Motion l m :=
  signedShear (offsets l (width_lt p) (width_lt q) (width_ne e)) (t:=0) (.inl rfl)

def elementary (T : Motion l m) (u v : N M) :=
  (∃ n, n < l ∧ T = prefixFlip l n T.pos ∧ v = u) ∨
  (∃ r, ∃ p : r < m, T = transMotion l p ∧ v = u) ∨
  ∃ r, ∃ p : r < m, ∃ s, ∃ q : s < m, ∃ e : r ≠ s,
    T = skewMotion l p q e ∧ v = labels m r s u

theorem acts_star {T : Motion l m} (e : elementary T u v) (g : star (width M m) u) :
    star (width M m) v := by
  rcases e with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,p,_,q,t,_,rfl⟩
  · exact g
  · exact g
  exact label_valid p q t g

def expense (M : Model.{u}) (μ : M.obj) (β m : Nat) (Φ : N M → Real M → M.obj) (z : SR M) :=
  z = 0 ∨ ∃ a u v, Level (width M β) a ∧ star (width M m) u ∧
    ∃ T : Motion (width M β) m, elementary T u v ∧
      z = tapeErr M μ (inputCell M a) (Φ u) (action T (Φ v))

theorem motion_expense (h : within m Φ) (p : resolved β m k Φ) (d : NativeFair M μ)
    (δ : m = 2 ∨ m = 4)
    {z : SR M} (e : z ∈ costs β m k (sample (width M β) m k Φ)) :
    expense M μ β m Φ (density (width M β) * z) := by
  rcases e with rfl|⟨a,w,u,g,t⟩
  · left; grind only
  right
  let L := width M β
  let F := sample (width M β) m k Φ
  have f := sample_code h g L k a
  have pos : 0 < width M m := llt (zle _) (width_lt (r:=0) (by omega : 0 < m))
  rcases t with ⟨n,j,rfl⟩|⟨r,q,l,rfl⟩|⟨r,q,s,b,y,rfl⟩
  · let T := prefixFlip L n pos
    refine ⟨a,u,u,w,g,T,.inl ⟨n,j,rfl,rfl⟩,?_⟩
    symm
    apply tape_err_avg (h _ g) (action_unit d T (h _ g)) d w f (sample_code h g _ _ _) (sample_read p g)
    intro x z
    have v := sample_read p g (orbitFlip n x) ((prefix_flip_code x _ n).symm.trans
      (congrArg (prefixCode L n) z))
    rw [prefix_rows j] at v; exact v
  · let T := transMotion L q
    refine ⟨a,u,u,w,g,T,.inr (.inl ⟨r,q,rfl,rfl⟩),?_⟩
    symm
    apply tape_err_avg (h _ g) (action_unit d T (h _ g)) d w f (shiftedC (translatePerm q l) f)
      (sample_read p g)
    intro x z
    have v := sample_read p g _ ((prefix_translate L m r 0 x).trans z)
    rw [untranslate_rows L l q] at v
    exact v
  let T := skewMotion L q b y
  let c := label_valid q b y g
  refine ⟨a,u,_,w,g,T,.inr (.inr ⟨r,q,s,b,y,rfl,rfl⟩),?_⟩
  symm
  apply tape_err_avg (h _ g) (action_unit d T (h _ c)) d w f
    (shiftedC (shearPerm k q b y) (sample_code h c _ _ _)) (sample_read p g)
  intro x z
  have v := sample_read p c _ ((prefix_shear L q s 0 x).trans z)
  rw [unshear_rows L _ q b y] at v
  exact v

def tapeCentered (M : Model.{u}) (μ : M.obj) (β m : Nat) (Φ : N M → Real M → M.obj) (z : SR M) :=
  ∀ a u c v, Level (width M β) a → star (width M m) u → Level (width M β) c →
    star (width M m) v → tapeErr M μ (inputCell M a) (Φ u)
      (constantRail M (meanName M μ (width M β) c (Φ v))) ≤ spectralConstant M β m * z

theorem cylinder_gap (δ : m = 2 ∨ m = 4) (h : within m Φ) (d : NativeFair M μ)
    (p : resolved β m k Φ) : ∃ z, expense M μ β m Φ z ∧ tapeCentered M μ β m Φ z := by
  let l := width M β
  obtain ⟨z,e,_,b⟩ := grid_uniform_gap δ (sampled h β k)
  refine ⟨_,motion_expense h p d δ e,fun a u c v g w f t => ?_⟩
  have q := mean_in_unit d (h _ t) f
  have j := tape_err_avg (h _ w) (fixed_unit q) d g (sample_code h w l k a)
    (RC.const (meanName M μ l c (Φ v))) (sample_read p w) (fun _ _ => constant_value q.1 _)
  have y := sample_mean h p d t f
  unfold l at j
  rw [j,y]
  have r : 0 ≤ density l := embed_nonneg _
  have z := mul_le_mul_of_nonneg_left (b a u c v g w f t) r
  rw [show spectralConstant M β m * (density (width M β) * _) =
      density l * (spectralConstant M β m * _) from mul_left_comm _ _ _]
  exact z
end IU881.Freeze.Block.Fourier
