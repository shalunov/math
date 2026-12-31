import MartinLR.Transfer.Compose

/-! A finite internal certificate carries every intermediate kernel,
so that each positive pair can be followed back through all of its
conditional integral equations. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 100000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

variable {F : Γ → Fn M} {B W U : Γ → N M}
def layer (h b : N M) (f : Fn M) (i : N M) :=
  Grid.block f (volume b (IU823FO.cut h i))

def edge (n b : N M) (f : Fn M) (x y : N M) :=
  ∀ i j r s, i<n → j<n → r<b → s<b →
    0 < read y (i*b+r) (j*b+s) →
    0 < read x i j ∧ Cell (Grid.block f b j) (fiber b f j) r s

def Trace (h b : N M) (f : Fn M) (n z : N M) :=
  ∀ i, i<n → edge (volume b i) b (layer h b f (S i)) (look z i) (look z (S i))

def Stage (h b : N M) (f : Fn M) (T n z : N M) :=
  Trace h b f n z ∧ ∃ k, Law (volume b n) k T (layer h b f n) (read (look z n))

theorem layerD (h b : N M) (d : Inside f) (i : Num A I) :
    FnV A (fun z => layer h b f (I z)) := by
  let w := volumeD (Num.const b) ((Num.const h).cut i)
  exact blockD (FnV.fixed d) w.up (Num.norm (V.last A))

theorem cellD (c : Num A I) (f : FnV A F) (x : Num A J) (y : Num A K) :
    D A (fun z => Cell (I z) (F z) (J z) (K z)) :=
  ((sigmaD y f).le (timesD (x.add (Num.const _)) c)).and
    ((timesD x c).le (sigmaD y.s f))

theorem fiberV (b : N M) (f : FnV A F) (j : Num A J) :
    FnV A (fun z => fiber b (F z) (J z)) :=
  timesD (Num.const _) (f.up.call
    ((timesD j (Num.const b)).up.add (Num.norm (V.last A))))

theorem edgeD (b : N M) (n : Num A I) (f : FnV A F) (p : Num A J) (q : Num A K) :
    D A (fun z => edge (I z) b (F z) (J z) (K z)) := by
  apply D.allN
  apply D.allN
  apply D.allN
  apply D.allN
  let i := (Num.norm (V.last A)).up.up.up
  let j := (Num.norm (V.last A.up)).up.up
  let r := (Num.norm (V.last A.up.up)).up
  let s := Num.norm (V.last A.up.up.up)
  let b' := Num.const (A:=A.up.up.up.up) b
  let x := p.up.up.up.up.look (i.cp j)
  let y := q.up.up.up.up.look (((timesD i b').add r).cp ((timesD j b').add s))
  let g := f.up.up.up.up
  exact (i.lt n.up.up.up.up).imp ((j.lt n.up.up.up.up).imp
    ((r.lt b').imp ((s.lt b').imp (((Num.const _).lt y).imp
      (((Num.const _).lt x).and (cellD (blockD g b' j) (fiberV b g j) r s))))))

theorem traceD (h b : N M) (d : Inside f) (n : Num A I) (z : Num A J) :
    D A (fun a => Trace h b f (I a) (J a)) := by
  let i := Num.norm (V.last A)
  exact D.allN ((i.lt n.up).imp (edgeD b (volumeD (Num.const _) i)
    (layerD _ _ d i.s) (z.up.look i) (z.up.look i.s)))

theorem lawD (n : Num A I) (k : Num A J) (T : N M) (f : FnV A F) (w : Num A K) :
    D A (fun z => Law (I z) (J z) T (F z) (read (K z))) := by
  let i := Num.norm (V.last A)
  let j := Num.norm (V.last A.up)
  have r : D A (fun z => ∀ i, i<I z → sigma (I z) (read (K z) i)= J z*T) :=
    D.allN ((i.lt n.up).imp ((sigmaD (A:=A.up) (F:=fun z => read (K z.1) (asN M z.2)) n.up
      (w.up.up.look (i.up.cp j))).eq (timesD k.up (Num.const _))))
  have c : D A (fun z => ∀ j, j<I z →
      sigma (I z) (fun i => read (K z) i j)=J z*I z*F z j) :=
    D.allN ((i.lt n.up).imp ((sigmaD (A:=A.up) (F:=fun z t => read (K z.1) t (asN M z.2)) n.up
      (w.up.up.look (j.cp i.up))).eq (timesD (timesD k.up n.up) (f.up.call i))))
  exact (((Num.const (0:N M)).lt k).and (r.and c)).congr
    (fun z => ⟨fun h => ⟨h.1,readD _,h.2.1,h.2.2⟩,fun h => ⟨h.pos,h.rows,h.cols⟩⟩)

theorem stageD (h b : N M) (d : Inside f) (T) (n : Num A I) (z : Num A J) :
    D A (fun a => Stage h b f T (I a) (J a)) :=
  (traceD h b d n z).and (D.exN (lawD (volumeD (Num.const _) n.up)
    (Num.norm (V.last A)) T (layerD _ _ d n.up) (z.up.look n.up)))

end Kernel
end CDF
end MartinLR.Transfer

