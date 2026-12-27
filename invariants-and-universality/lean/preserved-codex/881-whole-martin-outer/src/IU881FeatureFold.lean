import IU881BorelGap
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

def fold (n : N M) (J : N M → SR M) := (csum n (fun i => inc (J i))).re

theorem foldV {H : Γ → N M → SR M} (u : Num A i) (v : SV A.up (fun t => H t.1 (asN M t.2))) :
    SV A (fun t => fold (i t) (H t)) :=
  (csumV (J:=fun a b => inc (H a b)) u v.inc).re

theorem RC.folded (h : RC J) (u : Num A i) : SV A (fun t => fold (i t) J) :=
  (h.lift.sum u).re

theorem fold_zero (h : RC J) : fold 0 J = 0 := by rw [fold,sum_zero h.lift]; rfl
theorem fold_succ (h : RC J) (n : N M) : fold (S n) J = fold n J + J n := by
  rw [fold,sum_step h.lift]; rfl

theorem fold_mono (h : RC J) (g : RC K) (p : ∀ i, i < n → J i ≤ K i) : fold n J ≤ fold n K :=
  re_sum_mono h.lift g.lift p

theorem fold_congr (h : RC J) (g : RC K) (p : ∀ i, i < n → J i = K i) : fold n J = fold n K :=
  congrArg FC.re (sum_congr h.lift g.lift (fun i y => congrArg inc (p i y)))

theorem fold_add (h : RC J) (g : RC K) (n : N M) :
    fold n (fun i => J i + K i) = fold n J + fold n K := by
  simp only [fold,inc_add,sum_add h.lift g.lift]; rfl

theorem fold_scale (h : RC J) (n : N M) (s : SR M) :
    fold n (fun i => s * J i) = s * fold n J := by
  simp only [fold,inc_mul,sum_mul (inc s) h.lift]
  change s * _ - 0 * _ = _
  grind only

theorem fold_nil (n : N M) : fold n (fun _ => 0) = 0 :=
  congrArg FC.re (sum_nil n)

theorem fold_nonnegative (h : RC J) (p : ∀ i, i < n → 0 ≤ J i) : 0 ≤ fold n J :=
  (fold_nil n).symm.le.trans (fold_mono RC.zero h p)

theorem fold_append (h : RC J) (n k : N M) :
    fold (n +ₘ k) J = fold n J + fold k (fun b => J (n +ₘ b)) := by
  have v : RC (fun b => J (n +ₘ b)) := fun _ _ _ u => h ((Num.const n).add u)
  apply D.ind (r:=fun k => fold (n +ₘ k) J = fold n J + fold k (fun b => J (n +ₘ b))) _ _ _ k
  · let t := Num.norm (V.root M)
    exact (h.folded ((Num.const _).add t)).eq ((SV.const _).add (v.folded t))
  · rw [p0,fold_zero v,add_zero]
  intro a ih
  rw [ps,fold_succ h,fold_succ v,ih,add_assoc]

def multiply (M : Model.{u}) (T : M.obj) (i : N M) (v : FC M) :=
  inc (v.re * (entry M T i).re)
theorem multiply_update (M : Model.{u}) : Update M (multiply M) :=
  fun h b y => (y.re.mul (entryV h b).re).inc

def product (n : N M) (J : N M → SR M) :=
  (runAt (multiply M) (graphOn M M.omega (fun t => (inc (J (asN M t))).code)) 1 n).re

theorem productV {H : Γ → N M → SR M} (u : Num A i)
    (v : SV A.up (fun t => H t.1 (asN M t.2))) :
    SV A (fun t => product (i t) (H t)) :=
  by
    have g : V A (fun a => graphOn M M.omega (fun t => (inc (H a (asN M t))).code)) := by
      apply vgraph (V.const _)
      exact v.inc
    exact (runV (multiply_update _) g (CV.const 1) u).re

theorem RC.productV (h : RC J) (u : Num A i) : SV A (fun t => product (i t) J) :=
  Fourier.productV u (h (Num.norm (V.last _)))

theorem product_zero (J : N M → SR M) : product 0 J = 1 := by
  rw [product,run_zero (multiply_update M)]; rfl

theorem product_step (h : RC J) (n : N M) : product (S n) J = product n J * J n := by
  rw [product,run_next (multiply_update M),multiply,entry,rd_graph h.lift.base n.ok,asFC_code]
  simp only [asN_v]
  rfl

theorem product_congr (h : RC J) (g : RC K) (p : ∀ i, i < n → J i = K i) :
    product n J = product n K := by
  apply D.ind (r:=fun k => k ≤ n → product k J = product k K) _ _ _ n (.inl rfl)
  · let t := Num.norm (V.root M)
    exact (t.le (Num.const _)).imp ((h.productV t).eq (g.productV t))
  · intro _; rw [product_zero,product_zero]
  intro a ih t
  rw [product_step h,product_step g,ih (.inr (Sle.mp t)),p a (Sle.mp t)]
end IU881.Freeze.Block.Fourier
