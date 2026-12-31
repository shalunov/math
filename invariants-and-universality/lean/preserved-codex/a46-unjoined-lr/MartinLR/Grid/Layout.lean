import MartinLR.Grid.Node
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

/-- Levels counted from the bottom. Level zero consists of singleton cells.
    A draw at height i picks a parent at height S i. -/
structure Layout (M : Model.{u}) where
  tops : N M
  fan : N M
  depth : N M
  topPos : 0 < tops
  fanPos : 0 < fan

namespace Layout
variable (L : Layout M)
def count (l : N M) := L.tops * volume L.fan (cut L.depth l)
def width (l : N M) := volume L.fan l
def size := L.tops * volume L.fan L.depth
def mean (t : N M) (f : Fn M) (l i : N M) := (t * L.count l) * block f (L.width l) i
def children (t : N M) (f : Fn M) (l i j : N M) := L.mean t f l (i*L.fan+j)
def hit (q t : N M) (f : Fn M) (l i : N M) :=
  bit (M:=M) (Wins q L.fan (L.children t f l i))
def hits (q t : N M) (f : Fn M) (l : N M) :=
  L.width (S l) * sigma (L.count (S l)) (L.hit q t f l)
def energy (t : N M) (f : Fn M) (l : N M) :=
  L.fan * L.width l * sigma (L.count l) (fun i => L.mean t f l i * L.mean t f l i)

variable {J I : Γ → N M} {F : Γ → Fn M}
theorem countD (l : Num A J) : Num A (fun z => L.count (J z)) :=
  timesD (Num.const _) (volumeD (Num.const _) ((Num.const _).cut l))
theorem widthD (l : Num A J) : Num A (fun z => L.width (J z)) :=
  volumeD (Num.const _) l
theorem meanD (t : N M) (u : FnV A F) (l : Num A J) (i : Num A I) :
    Num A (fun z => L.mean t (F z) (J z) (I z)) :=
  timesD (timesD (Num.const _) (L.countD l)) (blockD u (L.widthD l) i)
theorem childrenD (t : N M) (u : FnV A F) (l : Num A J) (i : Num A I) :
    FnV A (fun z => L.children t (F z) (J z) (I z)) :=
  L.meanD t u.up l.up ((timesD i.up (Num.const _)).add (Num.norm (V.last _)))
theorem hitD (q t : N M) (u : FnV A F) (l : Num A J) (i : Num A I) :
    Num A (fun z => L.hit q t (F z) (J z) (I z)) :=
  bitD (winsD (Num.const _) (Num.const _) (L.childrenD t u l i))
theorem hitsD (q t : N M) (u : FnV A F) (l : Num A J) :
    Num A (fun z => L.hits q t (F z) (J z)) :=
  timesD (L.widthD l.s) (sigmaD (F:=fun z => L.hit q t (F z) (J z))
    (L.countD l.s) (L.hitD q t u.up l.up (Num.norm (V.last _))))
theorem mean_in (t : N M) (u : Inside f) (l : N M) : Inside (L.mean t f l) :=
  graph_exists (L.meanD t (FnV.fixed u) (Num.const _) (Num.norm (V.root M)))
theorem child_in (t : N M) (u : Inside f) (l i : N M) : Inside (L.children t f l i) :=
  graph_exists (L.meanD t (FnV.fixed u) (Num.const _)
    ((Num.const _).add (Num.norm (V.root M))))
theorem hit_in (q t : N M) (u : Inside f) (l : N M) : Inside (L.hit q t f l) :=
  graph_exists (L.hitD q t (FnV.fixed u) (Num.const _) (Num.norm (V.root M)))
theorem hits_in (q t : N M) (u : Inside f) : Inside (L.hits q t f) :=
  graph_exists (L.hitsD q t (FnV.fixed u) (Num.norm (V.root M)))
theorem energy_in (t : N M) (u : Inside f) : Inside (L.energy t f) := by
  let l := Num.norm (V.root M)
  let i := L.meanD t (FnV.fixed u) l.up (Num.norm (V.last _))
  exact graph_exists (timesD (timesD (Num.const _) (L.widthD l)) (sigmaD
    (F:=fun z j => L.mean t f (asN M z) j * L.mean t f (asN M z) j)
    (L.countD l) (timesD i i)))

theorem positive : 0 < L.size := mul_pos L.topPos (vol_pos L.fanPos _)
theorem widthS (l : N M) : L.width (S l) = L.fan * L.width l := volS _ _
theorem countS (h : i < L.depth) : L.count i = L.count (S i) * L.fan := by
  obtain ⟨c,hc⟩ := apart (Sle.mpr h)
  have d : cut L.depth i = S c := by rw [hc,sp,←ps,cut_plus]
  have e : cut L.depth (S i) = c := by rw [hc,cut_plus]
  rw [count,count,d,e,volS]
  grind
theorem exact_size (h : i ≤ L.depth) : L.count i * L.width i = L.size := by
  obtain ⟨c,hc⟩ := apart h
  rw [count,width,size,hc,cut_plus,plus_eq,vol_add]
  grind
theorem normalized (u : Inside f) (t : N M) (h : i ≤ L.depth) :
    L.width i * sigma (L.count i) (L.mean t f i) = L.size * t * sigma L.size f := by
  unfold mean
  rw [sum_lmul _ (block_in u _),sum_blocks u,L.exact_size h]
  exact (show L.width i * (t * L.count i * sigma L.size f) =
      (L.count i * L.width i)*t*sigma L.size f by grind).trans
    (by rw [L.exact_size h])
theorem bounded (u : Inside f) (v : ∀ j, j < L.size → f j ≤ q) (t : N M)
    (h : i ≤ L.depth) (w : j < L.count i) : L.mean t f i j ≤ t*(L.size*q) := by
  have z := block_bound (m:=L.width i) u (by rw [L.exact_size h];exact v) w
  exact ll (mul_lle _ z) (Or.inl (by rw [←L.exact_size h];grind))
theorem average (u : Inside f) (t : N M) (h : i < L.depth) (j : N M) :
    sigma L.fan (L.children t f i j) = L.fan * L.mean t f (S i) j := by
  change sigma L.fan (fun k => t*L.count i*block f (L.width i) (j*L.fan+k)) = _
  have z : Inside (fun k => block f (L.width i) (j*L.fan+k)) :=
    graph_exists ((FnV.fixed (block_in u _)).call ((Num.const _).add (Num.norm (V.root M))))
  rw [sum_lmul _ z,show sigma L.fan (fun k => block f (L.width i) (j*L.fan+k)) =
    block f (L.fan*L.width i) j from block_block u _ _ _,L.countS h,mean,L.widthS]
  grind
end Layout

end MartinLR.Grid
