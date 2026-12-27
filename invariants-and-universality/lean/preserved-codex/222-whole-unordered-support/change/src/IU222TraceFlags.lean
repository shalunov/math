import IU222ProfileMetric
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


variable {T L : N M → Real M → N M} {f g : Fn M} {a z : N M} {W : Stream M}

def traceAt (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (r : Real M) (i : N M) (v : Real M) :
    Stream M := fun z j => profile k f G E n T b d z j i r v

theorem traceAtD (h : Chart k f) (G : M.obj) (E : Real M) (n : N M)
    (t : Indices M T) (b d : N M) (r : Real M) (i : N M) (v : Real M) :
    StreamD M (traceAt k f G E n T b d r i v) :=
  fun l m => profileD h G E n t b d l m (Num.const i) (RV.const r) (RV.const v)

def Ball (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (W : Stream M) (r : Real M) (i v : N M) :=
  Close (traceAt k f G E n T b d r i (unword v)) W

theorem distD (h : Chart k f) (G : M.obj) (E : Real M) (n : N M)
    (t : Indices M T) (b d : N M) (w : StreamD M W)
    {r v : Γ → Real M} {i z m : Γ → N M} (y : RV A r) (l : Num A i) (u : RV A v)
    (e : Num A z) (a : Num A m) :
    Num A (fun s => Dist (traceAt k f G E n T b d (r s) (i s) (v s)) W (z s) (m s)) := by
  apply Num.iter (s:=fun s j c => plus c
    (square (gap (profile k f G E n T b d (z s) j (i s) (r s) (v s)) (W (z s) j))))
    (Num.const _) a
  let j := (Num.norm (V.last A)).up
  let c := gapD (profileD h G E n t b d e.up.up j l.up.up y.up.up u.up.up) (w e.up.up j)
  exact (Num.norm (V.last A.up)).add (weightedD c c)

theorem ballD (h : Chart k f) (G : M.obj) (E : Real M) (n : N M)
    (t : Indices M T) (b d : N M) (w : StreamD M W) :
    Flags M (Ball k f G E n T b d W) := by
  intro Γ A r i v y l u
  let c := (Num.norm (V.last A)).up.up.up
  let a := (Num.norm (V.last A.up)).up.up
  let m := (Num.norm (V.last A.up.up)).up
  let z := Num.norm (V.last A.up.up.up)
  exact D.exN (D.allN (D.exN (D.allN ((m.le z).imp
    ((distD h G E n t b d w y.up.up.up.up l.up.up.up.up (unwordD u.up.up.up.up) z a).le
      (weightedD c (weightedD z z)))))))

theorem in_ball (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (W : Stream M) (r : Real M) (i : N M) (s : Real M) :
    Ball k f G E n T b d W r i (Cyl s d) ↔ Close (traceAt k f G E n T b d r i s) W := by
  have c : traceAt k f G E n T b d r i s = traceAt k f G E n T b d r i (unword (Cyl s d)) := by
    funext z j
    have y : displaced b d j r s = displaced b d j r (unword (Cyl s d)) := by
      apply cyl_eq
      intro l e
      rw [add_bit,add_bit,agreeCyl (unword_cyl (Cyl s d)) l e]
    unfold traceAt profile; rw [y]
  rw [c]; rfl

end Directions
end IU222FO.Decode
