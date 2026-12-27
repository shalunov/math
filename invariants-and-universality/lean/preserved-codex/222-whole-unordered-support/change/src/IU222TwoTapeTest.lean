import IU222SampleAnchors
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

def Near (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (r : Real M) (i : N M) (v s : Real M)
    (j : N M) (w : Real M) :=
  Close (traceAt k f G E n T b d r i v) (traceAt k f G E n T b d s j w)

theorem pairCostD (h : Chart k f) (G : M.obj) (E : Real M) (n : N M)
    (t : Indices M T) (b d : N M)
    {r v s w : Γ → Real M} {i j z m : Γ → N M}
    (r₀ : RV A r) (i₀ : Num A i) (v₀ : RV A v) (s₀ : RV A s) (j₀ : Num A j) (w₀ : RV A w)
    (e : Num A z) (a : Num A m) :
    Num A (fun u => Dist (traceAt k f G E n T b d (r u) (i u) (v u))
      (traceAt k f G E n T b d (s u) (j u) (w u)) (z u) (m u)) := by
  apply Num.iter (s:=fun u l c => plus c
    (square (gap (profile k f G E n T b d (z u) l (i u) (r u) (v u))
      (profile k f G E n T b d (z u) l (j u) (s u) (w u))))) (Num.const _) a
  let l := (Num.norm (V.last A)).up
  let c := gapD (profileD h G E n t b d e.up.up l i₀.up.up r₀.up.up v₀.up.up)
    (profileD h G E n t b d e.up.up l j₀.up.up s₀.up.up w₀.up.up)
  exact (Num.norm (V.last A.up)).add (weightedD c c)

theorem nearD (h : Chart k f) (G : M.obj) (E : Real M) (n : N M)
    (t : Indices M T) (b d : N M)
    {r v s w : Γ → Real M} {i j : Γ → N M}
    (r₀ : RV A r) (i₀ : Num A i) (v₀ : RV A v) (s₀ : RV A s) (j₀ : Num A j) (w₀ : RV A w) :
    D A (fun u => Near k f G E n T b d (r u) (i u) (v u) (s u) (j u) (w u)) := by
  let c := (Num.norm (V.last A)).up.up.up
  let a := (Num.norm (V.last A.up)).up.up
  let m := (Num.norm (V.last A.up.up)).up
  let z := Num.norm (V.last A.up.up.up)
  apply D.exN; apply D.allN; apply D.exN; apply D.allN
  exact (m.le z).imp ((pairCostD h G E n t b d r₀.up.up.up.up i₀.up.up.up.up v₀.up.up.up.up
    s₀.up.up.up.up j₀.up.up.up.up w₀.up.up.up.up z a).le (weightedD c (weightedD z z)))

theorem directionD (d : N M) {r : Γ → Real M} (u : RV A r) :
    D A (fun a => Nonzero d (r a)) := by
  let i := Num.norm (V.last A)
  exact D.exN ((i.lt (Num.const _)).and ((bitD u.up i).eq (Num.const _)))

theorem fitsD (h : Chart k f) (G : M.obj) (E : Real M) (n : N M)
    (t : Indices M T) (b d : N M) (e : Indices M L)
    {a : Γ → N M} {s r : Γ → Real M} (l : Num A a) (q : RV A s) (u : RV A r) :
    D A (fun w => Fits k f G E n T b d L (a w) (s w) (r w)) := by
  let i := Num.norm (V.last A)
  let v := RV.view (V.last A.up)
  exact D.allN ((i.lt (Num.const _)).imp (((e i u.up).eq l.up).imp
    (allR ((directionD d v).imp (nearD h G E n t b d u.up.up i.up v q.up.up
      (selectAtD n e l.up.up q.up.up) (RV.const _))))))

end Directions
end IU222FO.Decode
