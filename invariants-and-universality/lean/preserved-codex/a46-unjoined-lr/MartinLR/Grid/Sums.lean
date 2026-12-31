import MartinLR.Grid.Arithmetic
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

theorem fnProd (u : Inside f) (v : Inside g) : Inside (fun i => f i * g i) :=
  graph_exists (timesD ((FnV.fixed u).call (Num.norm (V.root M)))
    ((FnV.fixed v).call (Num.norm (V.root M))))

theorem fnPlus (u : Inside f) (v : Inside g) : Inside (fun i => f i + g i) :=
  inside_add u v

theorem fnComp (u : Inside f) (v : Inside g) : Inside (fun i => f (g i)) :=
  graph_exists ((FnV.fixed u).call ((FnV.fixed v).call (Num.norm (V.root M))))

theorem sum_add (u : Inside f) (v : Inside g) (n : N M) :
    sigma n (fun i => f i + g i) = sigma n f + sigma n g :=
  sigma_add u v n

theorem sum_lmul (x : N M) (u : Inside f) (n : N M) :
    sigma n (fun i => x * f i) = x * sigma n f := sigma_times x u n

theorem sum_rmul (u : Inside f) (x n : N M) :
    sigma n (fun i => f i * x) = sigma n f * x := by
  simpa only [←mul_eq,times_comm x] using sigma_times x u n

theorem sum_const (n x : N M) : sigma n (fun _ => x) = n * x := rfl

theorem sum_cap (u : Inside f) (v : ∀ i, i < n → f i ≤ x) :
    sigma n f ≤ n * x := sigma_mono u (inside_const x) v

theorem sum_join (u : Inside f) (a b : N M) :
    sigma (a+b) f = sigma a f + sigma b (fun i => f (a+i)) := by
  have t : Inside (fun i => f (a+i)) :=
    graph_exists ((FnV.fixed u).call ((Num.const a).add (Num.norm (V.root M))))
  apply D.ind (r:=fun b => sigma (plus a b) f = plus (sigma a f)
    (sigma b (fun i => f (a+i)))) _ _ _ b
  · let i := Num.norm (V.root M)
    exact (sigmaD ((Num.const _).add i) (FnV.fixed u)).eq
      ((Num.const _).add (sigmaD i (FnV.fixed t)))
  · rw [p0,sigma0 t,p0]
  intro i h
  rw [ps,sigmaS u,h,sigmaS t,IU821FO.add_assoc]
  rfl

def block (f : Fn M) (w i : N M) := sigma w (fun j => f (i*w+j))

theorem blockD {F : Γ → Fn M} {W I : Γ → N M}
    (u : FnV A F) (w : Num A W) (i : Num A I) :
    Num A (fun a => block (F a) (W a) (I a)) :=
  sigmaD (F:=fun a j => F a (I a * W a + j)) w
    (u.up.call ((timesD i w).up.add (Num.norm (V.last _))))

theorem block_in (u : Inside f) (w : N M) : Inside (block f w) :=
  graph_exists (blockD (FnV.fixed u) (Num.const w) (Num.norm (V.root M)))

theorem sum_blocks (u : Inside f) (w n : N M) :
    sigma n (block f w) = sigma (n*w) f := by
  have t := block_in u w
  apply D.ind (r:=fun n => sigma n (block f w) = sigma (times n w) f) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (sigmaD i (FnV.fixed t)).eq (sigmaD (timesD i (Num.const _)) (FnV.fixed u))
  · rw [times0,sigma0 u,sigma0 t]
  intro i h
  rw [timesS,plus_eq,sum_join u,sigmaS t,h]
  rfl

theorem index_lt (hi : i < n) (hj : j < m) : i*m+j < n*m := by
  have h : i*m+m ≤ n*m := by
    have e := mul_rle (Sle.mpr hi) m
    rwa [←mul_eq,timesS,plus_eq,mul_eq] at e
  exact tll (strictR _ hj) h

theorem block_bound (u : Inside f) (v : ∀ i, i < n*m → f i ≤ x) (hi : i < n) :
    block f m i ≤ m*x :=
  sum_cap (f:=fun j => f (i*m+j))
    (graph_exists ((FnV.fixed u).call ((Num.const _).add (Num.norm (V.root M)))))
    (fun _ hj => v _ (index_lt hi hj))

theorem block_block (u : Inside f) (w n i : N M) :
    block (block f w) n i = block f (n*w) i := by
  let g := fun j => f (i*(n*w)+j)
  have h : Inside g := graph_exists ((FnV.fixed u).call
    ((Num.const _).add (Num.norm (V.root M))))
  change sigma n (fun j => block f w (i*n+j)) = sigma (n*w) g
  rw [←sum_blocks h]
  apply congrArg (sigma n)
  funext j
  apply congrArg (sigma w)
  funext k
  dsimp only [g]
  exact congrArg f (by grind)

theorem vol0 (b : N M) : volume b 0 = 1 := iter_zero _ (vol_step b)
theorem volS (b n : N M) : volume b (S n) = b * volume b n := iter_succ _ (vol_step b) _
theorem vol_add (b n m : N M) : volume b (n+m) = volume b n * volume b m := by
  apply D.ind (r:=fun i => volume b (plus n i) = times (volume b n) (volume b i)) _ _ _ m
  · let i := Num.norm (V.root M)
    exact (volumeD (Num.const _) ((Num.const _).add i)).eq
      (timesD (Num.const _) (volumeD (Num.const _) i))
  · rw [p0,vol0,times_one]
  intro i h
  rw [ps,volS,h,volS,mul_eq,mul_eq]
  grind

theorem vol_pos (h : 0 < b) (n : N M) : 0 < volume b n := by
  apply D.ind (r:=fun i => 0 < volume b i) _ _ _ n
  · exact (Num.const _).lt (volumeD (Num.const _) (Num.norm (V.root M)))
  · rw [vol0]; exact one_pos
  intro i v
  rw [volS]
  exact mul_pos h v

theorem step_sum (u : Inside f) (v : Inside g) (h : ∀ i, i < n → f (S i) + x ≤ f i + g i) :
    f n + n*x ≤ f 0 + sigma n g := by
  apply D.ind (r:=fun i => i ≤ n → plus (f i) (times i x) ≤ plus (f 0) (sigma i g)) _ _ _ n (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp ((((FnV.fixed u).call i).add (timesD i (Num.const _))).le
      ((Num.const _).add (sigmaD i (FnV.fixed v))))
  · intro _
    rw [times0,sigma0 v]
    exact refl _
  intro i ih hi
  have j := h i (Sle.mp hi)
  have e := ih (le_of_lt (Sle.mp hi))
  rw [sigmaS v,timesS]
  simp only [plus_eq] at e ⊢
  grind only

end MartinLR.Grid
