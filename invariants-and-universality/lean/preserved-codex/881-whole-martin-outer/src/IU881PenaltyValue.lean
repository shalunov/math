import IU881BranchSum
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
variable {J K L₁ L₂ : N M → SR M}
variable {r₁ r₂ : SR M}
variable {Z₁ Z₂ : N M → Real M → M.obj}
variable {R₁ : N M → N M → Real M → M.obj}

def simplex (m : Nat) (a : N M) (J : N M → SR M) :=
  (∀ c, belowWord m a c → interval (J c)) ∧ branch m a J = 1

def score (m : Nat) (a : N M) (J : N M → SR M) (t : SR M) :=
  branch m a (fun c => (1 - J c) * distSq (J c) t)

theorem score_nonneg (p : simplex m a J) (s : SR M) : 0 ≤ score m a J s :=
  branch_nonneg (fun i u => mul_nonneg (sub_nonneg.mpr (p.1 i u).2) (mul_self_nonneg _))

theorem score_term (p : simplex m a J) (h : belowWord m a c) (s : SR M) :
    (1-J c) * distSq (J c) s ≤ score m a J s :=
  branch_single (fun i u => mul_nonneg (sub_nonneg.mpr (p.1 i u).2) (mul_self_nonneg (J i - s))) h

def probs (m : Nat) (a : N M) (y : Real M) (c : N M) := cutVal M (raw d m a c y)

theorem probs_simplex (ad : AD M) (e : Level k a) (m : Nat) (y : Real M) :
    simplex m a (probs d m a y) := by
  have h (c : N M) (_ : belowWord m a c) : 0 ≤ probs d m a y c := cutVal_nonnegative _
  refine ⟨fun c g => ⟨h c g,cv_unit (ev_unit (raw_unit d ad e g) y)⟩,
    nonneg_ext (branch_nonneg h) zero_le_one ?_⟩
  rw [← branch_cut h]
  refine Eq.trans ?_ (raw_one d ad e m y)
  apply tree_congr
  exact fun _ u => cv_raw (ev_unit (raw_unit d ad e u) y)

theorem rest_value (ad : AD M) (e : Level k a) (h : belowWord m a c) (y : Real M) :
    (1-probs d m a y c).pos.v = rest m a c (fun b => raw d m a b y) := by
  have r := rest_cut (raw_typed d ad e m y) c
  have t := ev_unit (raw_unit d ad e h) y
  have w := complement_weight d ad e h y
  have p : inUnit M (rest m a c (fun b => raw d m a b y)) := by
    refine ⟨r,?_⟩
    rw [← w,cutAdd_comm t.1 r]
    exact cut_add_increasing r t.1
  have v := cv_add t p
  rw [w,cv_one] at v
  rw [probs,show 1-cutVal M (raw d m a c y) = cutVal M (rest m a c (fun b => raw d m a b y))
    from by grind only,cv_raw p]

theorem penalty_value (ad : AD M) (e : Level k a) (m : Nat) (y : Real M) (t : inUnit M X) :
    penalty d m a y X = (score m a (probs d m a y) (cutVal M X)).pos.v := by
  have p := probs_simplex d ad e m y
  unfold score
  rw [← branch_cut (J:=fun c => (1-probs d m a y c)*distSq (probs d m a y c) (cutVal M X))
    (fun c u => mul_nonneg (sub_nonneg.mpr (p.1 c u).2) (mul_self_nonneg _))]
  apply tree_congr
  intro c g
  have h := p.1 c g
  have v := from_square h.1 (cutVal_nonnegative X)
  rw [show (probs d m a y c).pos.v = raw d m a c y from cv_raw (ev_unit (raw_unit d ad e g) y),cv_raw t] at v
  rw [← from_prod (sub_nonneg.mpr h.2) (show 0 ≤ distSq (probs d m a y c) (cutVal M X)
    from mul_self_nonneg _),rest_value d ad e g,distSq,v]

def series (J : N M → SR M) := RC J ∧ ∃ t, ∀ i, fold i J ≤ t

theorem series.of_cut (h : RC J) (u : ∀ n, 0 ≤ J n) (p : CutSummable M (fun n => (J n).pos.v)) :
    series J := by
  obtain ⟨v,q,t⟩ := p
  have g := accSum v.1 v.2
  have y (k) := fold_nonnegative (n:=k) h (fun i _ => u i)
  have f (n : N M) : SumTo M (wordGraph M (fun i => (J i).pos.v)) n = (fold n J).pos.v := by
    apply D.ind (r:=fun k => SumTo M (wordGraph M (fun i => (J i).pos.v)) k = (fold k J).pos.v)
      (g.code.eq (h.folded (Num.norm (V.root M))).pos) _ _ n
    · rw [g.start,fold_zero h]; rfl
    intro i ih
    rw [g.step,ih,fold_succ h,from_sum (y i) (u i)]
  refine ⟨h,embed (rat q),fun k => ?_⟩
  rw [← from_order (y k) (embed_nonneg _),← f]
  exact fun i e => t i ((countableCutSum_has _ _).mpr ⟨k,e⟩)

variable {S₁ : N M → M.obj}

def rowQ (l : N M) (m : Nat) (x : Real M) (n : N M) :=
  probs d m (Cyl x (start l m n)) (observes d x)

def lossRow (l : N M) (m : Nat) (T : N M → M.obj) (x : Real M) (n : N M) :=
  score m (Cyl x (start l m n)) (rowQ d l m x n) (cutVal M (T n))

theorem loss_series (ad : AD M) (t : realSequence M S₁) (x : Real M)
    (p : CutSummable M (penaltyPath d l m S₁ x)) : series (lossRow d l m S₁ x) := by
  have e (i : N M) : Level (start l m i) (Cyl x (start l m i)) := ⟨x,rfl⟩
  have h (i) := score_nonneg (probs_simplex d ad (e i) m (observes d x)) (cutVal M (S₁ i))
  refine series.of_cut ?_ h ?_
  · intro Γ A i u
    apply branch_code (j':=fun v c => (1-rowQ d l m x (i v) c) *
      distSq (rowQ d l m x (i v) c) (cutVal M (S₁ (i v)))) m (cylD (RV.const x) (startV l m u))
    intro j y
    have r := cutValV (lawV d m (V.const (IU882.C M))
      (cylD (RV.const x) (startV l m u)) y (RV.const (observes d x)))
    have b := r.sub (cutValV (t.code u))
    exact ((SV.const 1).sub r).mul (b.mul b)
  have w : penaltyPath d l m S₁ x = fun i => (lossRow d l m S₁ x i).pos.v :=
    funext fun i => penalty_value d ad (e i) m (observes d x) (t.unit i)
  exact w ▸ p
end IU881.Freeze.Block.Fourier
