import IU222OuterBroad
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y F : Real M → Real M}


open IU863.Labels.Walsh Lean.Grind.OrderedRing
set_option maxHeartbeats 12000000
variable {m c h : N M} {A₀ B₀ : Real M → Z M}


open Directions
variable {B D : N M → Real M → Z M} {H R : Z M} {z : N M}
local notation "Σₜ" => IU863.Labels.Walsh.total


variable {B₀₀ : Real M → Real M → Z M} {l : N M}


def fine (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (u : Real M) (r s : Real M) (i c m z : N M) :=
  Dist (traceAt k f G E n T b d r i u)
      (traceAt k f G E n T b d s (mate G n r s i) u) z m ≤ weighted c (Decode.square z)

def settled (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (u : Real M) (r s : Real M) (c m a : N M) :=
  ∀ z, a ≤ z → ∀ i, i < n → fine k f G E n T b d u r s i c m z

def steady (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (u : Real M) (r s : Real M) (c : N M) :=
  Safe E r ∧ Safe E s ∧ ∀ m, ∃ a, settled k f G E n T b d u r s c m a

theorem fineD (y : Chart k f) (G : M.obj) (E : Real M) (n : N M) (t : Indices M T)
    (b d : N M) (u : Real M) {i c m z : Γ → N M} {r s : Γ → Real M}
    (v : RV A r) (p : RV A s) (a : Num A i) (w : Num A c) (l : Num A m) (q : Num A z) :
    IU823FO.D A (fun x => fine k f G E n T b d u (r x) (s x) (i x) (c x) (m x) (z x)) :=
  (pairCostD y G E n t b d v a (RV.const u) p (mateD G n v p a) (RV.const u) q l).le
    (weightedD w (weightedD q q))

theorem settledD (y : Chart k f) (G : M.obj) (E : Real M) (n : N M) (t : Indices M T)
    (b d : N M) (u : Real M) {c m a : Γ → N M} {r s : Γ → Real M}
    (v : RV A r) (p : RV A s) (w : Num A c) (l : Num A m) (q : Num A a) :
    IU823FO.D A (fun x => settled k f G E n T b d u (r x) (s x) (c x) (m x) (a x)) := by
  let z := Num.norm (V.last A)
  let i := Num.norm (V.last A.up)
  exact D.allN ((q.up.le z).imp (D.allN ((i.lt (Num.const _)).imp
    (fineD y G E n t b d u v.up.up p.up.up i w.up.up l.up.up z.up))))

theorem steadyD (y : Chart k f) (G : M.obj) (E : Real M) (n : N M) (t : Indices M T)
    (b d : N M) (u : Real M) {c : Γ → N M} {r s : Γ → Real M}
    (v : RV A r) (p : RV A s) (w : Num A c) :
    IU823FO.D A (fun x => steady k f G E n T b d u (r x) (s x) (c x)) := by
  let m := Num.norm (V.last A)
  let a := Num.norm (V.last A.up)
  exact (clearD acts E v).and ((clearD acts E p).and (D.allN (D.exN
    (settledD y G E n t b d u v.up.up p.up.up w.up.up m.up a))))

theorem steady_up (p : c ≤ a) (v : steady k f G E n T b d u r s c) :
    steady k f G E n T b d u r s a := by
  refine ⟨v.1,v.2.1,fun m => ?_⟩
  obtain ⟨j,w⟩ := v.2.2 m
  exact ⟨j,fun z l i g => ll (w _ l i g) (wt_monoL _ p)⟩

end Switch
end IU222FO.Decode
