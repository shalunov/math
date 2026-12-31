import MartinLR.Grid.Layout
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

namespace Layout
variable (L : Layout M)

theorem layer (u : Inside f) (v : ∀ j, j < L.size → f j ≤ q) (t : N M)
    (h : i < L.depth) :
    let Q := L.size*q
    let r := L.count (S i)
    let p := L.mean t f (S i)
    let c := L.mean t f i
    L.fan * sigma r (fun j => p j*p j) + Q*sigma r p ≤
      sigma (L.count i) (fun j => c j*c j) + r*(2*Q*Q) +
        t*Q*Q*sigma r (L.hit Q t f i) := by
  let Q := L.size*q
  let r := L.count (S i)
  let p := L.mean t f (S i)
  let c := L.mean t f i
  have ip := L.mean_in t u (S i)
  have ic := L.mean_in t u i
  have sh := L.hit_in Q t u i
  have ib := block_in (fnProd ic ic) L.fan
  have step (j : N M) (hj : j < r) :
      L.fan * (p j*p j) + Q*p j ≤ block (fun j => c j*c j) L.fan j + 2*Q*Q +
        t*Q*Q * L.hit Q t f i j :=
    node (L.child_in t u i j) (L.average u t h j) (L.bounded u v t (Sle.mpr h) hj)
  have z := sigma_mono
    (fnPlus (fnProd (inside_const _) (fnProd ip ip)) (fnProd (inside_const Q) ip))
    (fnPlus (fnPlus ib (inside_const _)) (fnProd (inside_const _) sh)) step
  rw [sum_add (fnProd (inside_const _) (fnProd ip ip)) (fnProd (inside_const Q) ip),
    sum_lmul _ (fnProd ip ip),sum_lmul _ ip,
    sum_add (fnPlus ib (inside_const _)) (fnProd (inside_const _) sh),
    sum_add ib (inside_const _),sum_lmul _ sh,sum_blocks (fnProd ic ic),←L.countS h] at z
  exact z

theorem descent (u : Inside f) (v : ∀ j, j < L.size → f j ≤ q)
    (a : 4*(L.size*q) ≤ t*sigma L.size f) (h : i < L.depth) :
    let Q := L.size*q
    L.energy t f (S i) + 2*L.size*Q*Q ≤ L.energy t f i + t*Q*Q*L.hits Q t f i := by
  let Q := L.size*q
  let r := L.count (S i)
  let p := L.mean t f (S i)
  let c := L.mean t f i
  let w := L.width (S i)
  let m := L.size
  have v' := mul_lle (m*Q) a
  have w' := mul_lle w (L.layer u v t h)
  have s : m*Q*(4*Q) = 2*m*Q*Q + 2*m*Q*Q := by grind
  have t' : m*Q*(t*sigma m f) = w*(Q*sigma r p) := by
    have eq := L.normalized u t (Sle.mpr h)
    calc _ = Q*(m*t*sigma m f) := by grind
         _ = Q*(w*sigma r p) := by rw [eq]
         _ = _ := by grind
  change m*Q*(4*Q) ≤ m*Q*(t*sigma m f) at v'
  rw [s,t'] at v'
  have r1 : w*(L.fan*sigma r (fun j => p j*p j) + Q*sigma r p) =
      L.energy t f (S i) + w*(Q*sigma r p) := by
    unfold energy
    dsimp [w,r,p]
    grind
  have r2 : w*(sigma (L.count i) (fun j => c j*c j) + r*(2*Q*Q) +
         t*Q*Q*sigma r (L.hit Q t f i)) =
      L.energy t f i + 2*m*Q*Q + t*Q*Q*L.hits Q t f i := by
    have e : w = L.fan * L.width i := L.widthS _
    have g : r*w = m := L.exact_size (Sle.mpr h)
    change _ = (L.fan * L.width i)*sigma (L.count i) (fun j => c j*c j) +
      2*m*Q*Q + t*Q*Q*(w*sigma r (L.hit Q t f i))
    rw [←e]
    generalize sigma r (L.hit Q t f i) = d
    rw [←g]
    grind
  rw [r1,r2] at w'
  change L.energy t f (S i) + 2*m*Q*Q ≤ L.energy t f i + t*Q*Q*L.hits Q t f i
  grind only

theorem start_bound (u : Inside f) (v : ∀ j, j < L.size → f j ≤ q)
    (h : L.fan*t*t ≤ L.depth) :
    L.energy t f 0 ≤ L.depth*L.size*(L.size*q)*(L.size*q) := by
  let Q := L.size*q
  have a := L.mean_in t u 0
  have z := sum_cap (fnProd a a) (x:=t*Q*(t*Q)) (n:=L.count 0) (fun j hj =>
    let v' := L.bounded u v t (zle _) hj
    ll (mul_rle v' _) (mul_lle _ v'))
  have w := mul_lle (L.fan * L.width 0) z
  apply ll w
  have k := mul_rle h (L.size*Q*Q)
  have s : L.fan * L.width 0 * (L.count 0*(t*Q*(t*Q))) =
      L.fan*t*t*(L.size*Q*Q) := by
    change _ = L.fan*t*t*(L.size*Q*Q)
    calc _ = L.fan*t*t*(L.count 0 * L.width 0*Q*Q) := by grind
         _ = _ := by rw [L.exact_size (zle _)]
  rw [s]
  exact ll k (Or.inl (by dsimp [Q];grind))

/-- Exact one-draw probability lower bound for all internal levels. The
    space has depth * size equiprobable atoms, with a parent repeated
    once per index it contains. Q is the common raw denominator times size.
    A mean at least 4/t yields probability at least 1/t of all fan chunks
    having mean strictly greater than 1/t. -/
theorem density (u : Inside f) (q0 : 0 < q) (v : ∀ j, j < L.size → f j ≤ q)
    (a : 4*(L.size*q) ≤ t*sigma L.size f) (h : L.fan*t*t ≤ L.depth) :
    L.depth * L.size ≤ t * sigma L.depth (L.hits (L.size*q) t f) := by
  let Q := L.size*q
  have p := mul_pos L.positive q0
  have w := L.hits_in Q t u
  have z := step_sum (L.energy_in t u) (fnProd (inside_const (t*Q*Q)) w)
    (n:=L.depth) (x:=2*L.size*Q*Q) (fun _ hi => L.descent u v a hi)
  rw [sum_lmul _ w] at z
  have b := L.start_bound u v h
  have d := zle (L.energy t f L.depth)
  apply dropR p
  apply dropR p
  have e : L.depth*(2*L.size*Q*Q) =
      L.depth*L.size*Q*Q + L.depth*L.size*Q*Q := by grind
  rw [e,show t*Q*Q*sigma L.depth (L.hits Q t f) =
    t*sigma L.depth (L.hits Q t f)*Q*Q by grind] at z
  dsimp only [Q] at z
  grind only

end Layout

end MartinLR.Grid
