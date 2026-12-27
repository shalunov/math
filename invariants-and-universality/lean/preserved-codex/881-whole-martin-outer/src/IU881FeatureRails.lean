import IU881FeatureMetric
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

theorem positive_test (q : QPos M) (h : 0 ≤ r₁) :
    cutHas r₁.pos.v q ↔ embed (rat q) < r₁ := by
  rw [← not_le,← from_order h (embed_nonneg _)]
  exact ⟨fun u v => qLt_irrefl _ ((rationalCut_has _ _).mp (v _ u)),
    fun w => Classical.byContradiction (fun t => w (rational_not_mem r₁.pos.ok t))⟩

theorem chord_test (q : QPos M) (h : narrow r₁) :
    cutHas (chord r₁).pos.v q ↔
    ¬ M.sub (CutOne M) (CutAdd M (CutMul M r₁.pos.v r₁.pos.v) (RationalCut M (qMul q q))) := by
  obtain ⟨a,b,_⟩ := chord_value h
  rw [positive_test q b.1,← cut_mul_rational]
  let t := embed (rat q)
  have u : 0 ≤ t := embed_nonneg _
  change t < chord r₁ ↔ ¬ M.sub (1 : SR M).pos.v
    (CutAdd M (CutMul M r₁.pos.v r₁.pos.v) (CutMul M t.pos.v t.pos.v))
  rw [from_prod h.1 h.1,from_prod u u,from_sum (mul_self_nonneg _) (mul_self_nonneg _),
    from_order zero_le_one (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
  constructor
  · intro g
    have y := mul_pos (sub_pos.mpr g) (show 0 < chord r₁+t by grind only)
    grind only
  intro g
  by_contra k
  have w := mul_nonneg (sub_nonneg.mpr (not_lt.mp k)) (add_nonneg u b.1)
  grind only

theorem chord_rails (h : UnitRail M P) (v : ∀ x, narrow (cutVal M (P x))) :
    UnitRail M (fun x => (chord (cutVal M (P x))).pos.v) := by
  refine ⟨⟨fun x => (cutValV (h.r.code x)).chordOf.pos,fun _ => NN.ok _,fun q => ?_⟩,
    fun x => (from_unit (chord_value (v x)).2.1.1 (chord_value (v x)).2.1.2).2⟩
  apply BTest.borel
  apply ((fixedRails (cutOne_mem M)).sub ((h.r.mul h.r).add (fixedRails (rationalCut_mem (qMul q q))))).neg.of_iff
  intro x
  rw [chord_test q (v x),cv_raw (ev_unit h x)]

def sequenceAt (Z : N M → Real M → M.obj) (x : Real M) (i : N M) :=
  cutVal M (Z i x)

structure Process (M : Model.{u}) (Z : N M → Real M → M.obj) : Prop where
  code : RailBank M Z
  unit : ∀ i, UnitRail M (Z i)

theorem Process.seq (h : Process M Z₁) (x : Real M) : boundedSeq (sequenceAt Z₁ x) :=
  ⟨fun _ _ _ i => cutValV (h.code i (RV.const _)),fun i =>
    ⟨cutVal_nonnegative _,cv_unit (ev_unit (h.unit i) x)⟩⟩

theorem Process.scaled (h : Process M Z₁) (w : narrow δ) (i : N M) :
    UnitRail M (fun x => (ray δ (sequenceAt Z₁ x) i).pos.v) := by
  have t : (fun x => (ray δ (sequenceAt Z₁ x) i).pos.v) =
      fun x => CutMul M (constantRail M δ x) (Z₁ i x) := by
    funext x
    have e := from_prod w.1 (cutVal_nonnegative (Z₁ i x))
    rw [cv_raw (ev_unit (h.unit i) x)] at e
    exact e.symm
  rw [t]; exact (fixed_unit (narrow_interval w)).mul (h.unit i)

theorem Process.other (h : Process M Z₁) (w : narrow δ) (i : N M) :
    UnitRail M (fun x => (arc δ (sequenceAt Z₁ x) i).pos.v) := by
  have t : ∀ x, narrow (ray δ (sequenceAt Z₁ x) i) :=
    fun x => narrow_mul w ((h.seq x).2 i)
  have e : (fun x => cutVal M (ray δ (sequenceAt Z₁ x) i).pos.v) =
      fun x => ray δ (sequenceAt Z₁ x) i :=
    funext fun x => constant_value (t x).1 x
  have u := chord_rails (h.scaled w i) (by intro x; rw [show cutVal M _ = _ from congrFun e x]; exact t x)
  simp only [congrFun e] at u
  exact u

def component (δ : SR M) (Z : N M → Real M → M.obj) (n a : N M) (x : Real M) :=
  (feature δ (sequenceAt Z x) n a).pos.v

theorem componentV (h : Process M Z₁) (δ : SR M) (u : Num A i) (v : Num A j) (t : RV A y) :
    V A (fun a => component δ Z₁ (i a) (j a) (y a)) := by
  have w := (SV.const δ).mul (cutValV (h.code (Num.norm (V.last A)) t.up))
  exact (tensorV (F:=fun a => ray δ (sequenceAt Z₁ (y a)))
    (G:=fun a => arc δ (sequenceAt Z₁ (y a))) u v w w.chordOf).pos

theorem comp_unit (h : Process M Z₁) (w : narrow δ) (n a : N M) :
    UnitRail M (component δ Z₁ n a) := by
  have u (k : N M) (x : Real M) := (feature_bound w (h.seq x) k).2 a
  have v (k : N M) : allRailCodes M (component δ Z₁ k a) → UnitRail M (component δ Z₁ k a) :=
    fun t => ⟨rails_from_codes (fun y => componentV h δ (Num.const _) (Num.const _) y)
      (fun _ => NN.ok _) t,fun x => (from_unit (u k x).1 (u k x).2).2⟩
  apply v
  apply D.ind (r:=fun k => allRailCodes M (component δ Z₁ k a)) _ _ _ n
  · apply D.allN
    have i := Num.norm (V.last (base M))
    exact (vcut (V.const (IU882.C M)) ((qReadV i.v).up.mem
      (componentV h δ (Num.norm (V.root M)).up.up (Num.const _) (RV.view (V.last _))))).mem (V.const _)
  · have e : component δ Z₁ 0 a = constantRail M 1 := by
      funext x; unfold component feature tensor; rw [product_zero]; rfl
    rw [e]; exact rail_codes (fixed_unit ⟨zero_le_one,le_rfl⟩).r
  intro k ih
  let R (x : Real M) := factor (ray δ (sequenceAt Z₁ x)) (arc δ (sequenceAt Z₁ x)) a k
  have r : UnitRail M (fun x => (R x).pos.v) := by
    by_cases b : lowBit k a
    · simp only [R,factor,ite_eq_left b]; exact h.scaled w k
    simp only [R,factor,ite_eq_right b]; exact h.other w k
  have j : component δ Z₁ (S k) a = fun x => CutMul M (component δ Z₁ k a x) (R x).pos.v := by
    funext x
    have l : 0 ≤ R x := by
      have y := narrow_mul w ((h.seq x).2 k)
      unfold R factor; split
      · exact y.1
      exact (chord_value y).2.1.1
    exact (congrArg (fun t : SR M => t.pos.v)
      (product_step (factor_code ((h.seq x).1.rayOf δ) ((h.seq x).1.arcOf δ) a) k)).trans
      (from_prod (u k x).1 l).symm
  rw [j]; exact rail_codes ((v k ih).mul r).r

theorem component_process (h : Process M Z₁) (w : narrow δ) (n : N M) :
    Process M (component δ Z₁ n) :=
  ⟨fun i y => componentV h δ (Num.const n) i y,comp_unit h w n⟩

theorem component_value (h : Process M Z₁) (w : narrow δ) (n : N M) (x : Real M) :
    sequenceAt (component δ Z₁ n) x = feature δ (sequenceAt Z₁ x) n :=
  funext fun a => constant_value ((feature_bound w (h.seq x) n).2 a).1 x
end IU881.Freeze.Block.Fourier
