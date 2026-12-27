import IU863Offsets
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels.Walsh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
variable {n m l : N M}
open Masking Vote


def excluded (A m : N M) (u a : Real M) := Out A (ev m) (join a u)
def lose (D m i t : N M) (u a : Real M) :=
  ¬Accept D (ev m) i (join a u) (join (twist t u a) u)

theorem excludedD (B m : N M) (v : RV A x) (q : RV A y) :
    D A (fun t => excluded B m (x t) (y t)) :=
  ((Num.const _).look (cylD (q.join v) (Num.const _))).eq (Num.const _)

theorem loseD (D m : N M) (d : Num A i) (e : Num A j) (v : RV A x) (q : RV A y) :
    IU823FO.D A (fun t => lose D m (i t) (j t) (x t) (y t)) :=
  (((Num.const _).look (d.cp ((cylD (q.join v) (Num.const _)).cp
    (cylD ((twistD e v q).join v) (Num.const _))))).eq (Num.const _)).neg

theorem excludedR (B m : N M) (u : Real M) : Region M (excluded B m u) :=
  fun q => excludedD _ _ (RV.const _) q
theorem loseR (D m i j : N M) (u : Real M) : Region M (lose D m i j u) :=
  fun q => loseD _ _ (Num.const _) (Num.const _) (RV.const _) q
theorem excludedL (B m : N M) (u : Real M) : Local m (excluded B m u) := by
  intro a b e
  have t := cyl_eq (join_agree e (show Agree u u m from fun _ _ => rfl))
  unfold excluded Out; rw [t]; exact id
theorem loseL (D m i t : N M) (u : Real M) : Local m (lose D m i t u) := by
  intro a b e
  have p : Agree u u m := fun _ _ => rfl
  unfold lose Accept
  rw [cyl_eq (join_agree e p),cyl_eq (join_agree (twist_agree t u a b e) p)]
  exact id

theorem outR (A m : N M) : Region M (Out A m) := by
  intro Γ B x v; unfold Out; jl
theorem outL (A m : N M) : Local m (Out A m) := by
  intro a b e; unfold Out; rw [cyl_eq e]; exact id
theorem missR (D m i : N M) : Region M (Miss D m i) := by
  intro Γ B x v
  unfold Miss Accept
  jl
  exact maskD v
theorem missL (D m i : N M) : Local (ev m) (Miss D (ev m) i) := by
  intro a b e; unfold Miss Accept; rw [cyl_eq e,cyl_eq (mask_agree e)]; exact id

def costOut (B m : N M) (u : Real M) := mass m (weight (excluded B m u))
def costMiss (D m i t : N M) (u : Real M) := mass m (weight (lose D m i t u))
theorem costOutD (B m : N M) (v : RV A x) : ZV A (fun t => costOut B m (x t)) :=
  massD (F:=fun t => weight (excluded B m (x t))) _
    (oneD (excludedD B m v.up (sampleD _ (Num.norm (V.last _)))) (.const _))
theorem costMissD (D m : N M) (v : Num A i) (w : Num A j) (t : RV A x) :
    ZV A (fun a => costMiss D m (i a) (j a) (x a)) :=
  massD (F:=fun a => weight (lose D m (i a) (j a) (x a))) _
    (oneD (loseD _ _ v.up w.up t.up (sampleD _ (Num.norm (V.last _)))) (.const _))

theorem out_total (B m : N M) : mass m (costOut B m) = num (size (Out B (ev m)) (ev m)) :=
  (splitMass (weightR (outR B _)) (weightFlat (outL _ _))).trans
    (massSize (outR _ _) (outL _ _))
theorem miss_total (D m n : N M) :
    mass m (costMiss D m n 0) = num (size (Miss D (ev m) n) (ev m)) := by
  have t := (splitMass (m:=m) (weightR (missR D _ n)) (weightFlat (missL _ _ _))).trans
    (massSize (missR _ _ _) (missL _ _ _))
  rw [← t]
  apply massEq; intro b
  apply massEq; intro a
  unfold weight Miss lose
  dsimp only; rw [original]

theorem twist_size (B m t : N M) (u : Real M) :
    size (fun a => excluded B m u (twist t u a)) m = size (excluded B m u) m := by
  have z : Region M (excluded B m u) := excludedR B m u
  have e := excludedL B m u
  have g : Region M (fun a => excluded B m u (twist t u a)) :=
    fun d => z (twistD (Num.const _) (RV.const _) d)
  have b : Local m (fun a => excluded B m u (twist t u a)) :=
    fun a b h => e _ _ (twist_agree _ _ a b h)
  apply neqZ.mp
  rw [← massSize g b,← massSize z e]
  exact twistMass _ _ (weightR z) (weightFlat e)
end IU863.Labels.Walsh
end
