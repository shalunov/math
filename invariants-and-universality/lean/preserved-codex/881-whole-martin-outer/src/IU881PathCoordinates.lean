import IU881FeatureRails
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

theorem density_pos (n : N M) : 0 < density n := by
  have t := density_inverse n
  have v := step_nonnegative n
  apply lt_of_le_of_ne v
  intro e; have l : (0 : SR M) < 1 := zero_lt_one; grind only

theorem density_small (h : 0 ≤ δ) (w : 0 < ε) : ∃ n : N M, δ * density n < ε := by
  by_contra b
  exact w.not_ge (scale_vanish (s₂:=0) h (fun n => by
    rw [zero_add]; exact le_of_not_gt (fun t => b ⟨n,t⟩)))

theorem density_narrow (n : N M) : narrow (density (S n)) := by
  have y : density (S n)+density (S n) = density n := by
    unfold density; rw [← embed_add]; exact congrArg embed (NN.ext (mesh_half _))
  exact ⟨step_nonnegative _,y.le.trans ((from_order (step_nonnegative _) zero_le_one).mp (mesh_unit _))⟩

theorem Process.changed (g : Process M Z₁) (u : Process M Z₂) :
    Process M (fun i x => squareChange M (Z₁ i x) (Z₂ i x)) :=
  ⟨fun i y => square_change_V (g.code i y) (u.code i y),fun i => (g.unit i).change (u.unit i)⟩

theorem Process.composed (g : Process M Z₁) (h : NativeFair M μ) (T : Motion l m) :
    Process M (fun i => action T (Z₁ i)) :=
  ⟨fun i y => g.code i (T.code y),fun i => action_unit h T (g.unit i)⟩

theorem Process.fixed (h : boundedSeq J) :
    Process M (fun i => constantRail M (J i)) :=
  ⟨fun i _ => (h.1 i).pos,fun i => fixed_unit (h.2 i)⟩

def amount (M : Model.{u}) (μ E : M.obj) := cutVal M (IU823FO.read M μ E)

theorem amount_unit (d : NativeFair M μ) (e : M.mem E (ActualBorel M)) :
    interval (amount M μ E) := ⟨cutVal_nonnegative _,cv_unit ((raw_add d).unit e)⟩

theorem amount_order (d : NativeFair M μ) (e : M.mem E (ActualBorel M)) (b : M.mem B (ActualBorel M))
    (s : M.sub E B) : amount M μ E ≤ amount M μ B :=
  (cv_le ((raw_add d).unit e) ((raw_add d).unit b)).mpr (probability_mono d.1 e b s)

theorem amount_split (d : NativeFair M μ) (e : M.mem E (ActualBorel M)) (b : M.mem B (ActualBorel M))
    (s : M.sub B E) : amount M μ E = amount M μ (ClopenDiff M E B) + amount M μ B := by
  have t := raw_add d
  unfold amount
  rw [finite_split t.law e b s,cv_add (t.unit (borel_diff_two e b)) (t.unit b)]

theorem amount_top (d : NativeFair M μ) : amount M μ (IU882.C M) = 1 := by
  rw [amount,d.1.2.2.1,cv_one]

def means (M : Model.{u}) (μ E : M.obj) (Z : N M → Real M → M.obj) (i : N M) :=
  integ M μ (Z i) E

theorem Process.meansC (g : Process M Z₁) (μ E : M.obj) : RC (means M μ E Z₁) := by
  intro Γ A i v
  exact cutValV (railIntegralV (H:=fun a => Z₁ (i a)) μ (V.const _)
    (g.code v.up.up.up (RV.view (V.last _))))

theorem Process.path_eq (g : Process M Z₁) (n : N M) (x : Real M) :
    pathSum Z₁ n x = (fold n (sequenceAt Z₁ x)).pos.v := by
  have h := (g.seq x).1
  apply D.ind (r:=fun i => pathSum Z₁ i x = (fold i (sequenceAt Z₁ x)).pos.v) _ _ _ n
  · let t := Num.norm (V.root M)
    exact (pathSumV g.code t (RV.const _)).eq (h.folded t).pos
  · rw [pathSum,riseRow,sumTo_zero (path_row g.code g.unit x).1,fold_zero h]; rfl
  intro i ih
  have f := fold_nonnegative (n:=i) h (fun j _ => ((g.seq x).2 j).1)
  have e := from_sum f (cutVal_nonnegative (Z₁ i x))
  rw [cv_raw (ev_unit (g.unit i) x)] at e
  rw [path_sum_step g.code g.unit,fold_succ h]; simp only [ih]
  exact e

theorem Process.cut_test (g : Process M Z₁) (n : N M) (t : 0 ≤ δ) :
    BTest M (fun x => fold n (sequenceAt Z₁ x) ≤ δ) := by
  apply ((path_sum_rails g.code g.unit n).sub (fixedRails δ.pos.ok)).of_iff
  intro x
  rw [g.path_eq n x]
  exact from_order (fold_nonnegative (g.seq x).1 (fun i _ => ((g.seq x).2 i).1)) t

theorem Process.valueV (g : Process M Z₁) (u : Num A i) (v : RV A y) :
    SV A (fun t => fold (i t) (sequenceAt Z₁ (y t))) :=
  foldV (H:=fun t => sequenceAt Z₁ (y t)) u (cutValV (g.code (Num.norm (V.last _)) v.up))

theorem Process.partial (g : Process M Z₁) (x : Real M) (u : n ≤ k) :
    fold n (sequenceAt Z₁ x) ≤ fold k (sequenceAt Z₁ x) := by
  have y (j : N M) := fold_nonnegative (n:=j) (g.seq x).1 (fun i _ => ((g.seq x).2 i).1)
  rw [← from_order (y n) (y k),← g.path_eq,← g.path_eq]
  exact path_sum_inc g.code g.unit x u

theorem Process.summable (g : Process M Z₁) (x : Real M) :
    CutSummable M (fun i => Z₁ i x) ↔ ∃ b : SR M, ∀ k : N M, fold k (sequenceAt Z₁ x) ≤ b := by
  have y (j : N M) := fold_nonnegative (n:=j) (g.seq x).1 (fun i _ => ((g.seq x).2 i).1)
  constructor
  · rintro ⟨_,q,t⟩
    refine ⟨embed (rat q),fun k => ?_⟩
    rw [← from_order (y k) (embed_nonneg _),← g.path_eq]
    exact fun i h => t i ((countableCutSum_has _ _).mpr ⟨k,h⟩)
  rintro ⟨b,t⟩
  obtain ⟨q,r⟩ := b.pos.bound
  refine ⟨path_row g.code g.unit x,q,fun i h => ?_⟩
  obtain ⟨k,u⟩ := (countableCutSum_has _ _).mp h
  have v := (from_order (y k) ((y 0).trans (t 0))).mpr (t k)
  rw [← g.path_eq] at v
  exact r i (v i u)

def changeSeq (Z₁ Z₂ : N M → Real M → M.obj) (i : N M) (x : Real M) :=
  squareChange M (Z₁ i x) (Z₂ i x)
theorem metric_fold (h : Process M Z₁) (g : Process M Z₂) (n : N M) (x : Real M) :
    fold n (sequenceAt (changeSeq Z₁ Z₂) x) = metric n (sequenceAt Z₁ x) (sequenceAt Z₂ x) := by
  apply fold_congr ((h.changed g).seq x).1 ((h.seq x).1.squared (g.seq x).1)
  intro i _
  exact cv_square (ev_unit (h.unit i) x) (ev_unit (g.unit i) x)
end IU881.Freeze.Block.Fourier
