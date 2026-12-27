import IU222GridApprox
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


theorem prod_congr (u : Inside f) (v : Inside g) (e : ∀ i, i < m → f i = g i) :
    prodN f m = prodN g m := by
  refine D.ind (r:=fun j => j ≤ m → prodN f j = prodN g j) ?_ ?_ ?_ m (refl _)
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const _)).imp ((prodD (FnV.fixed u) j).eq (prodD (FnV.fixed v) j))
  · intro _; rw [prod0 u,prod0 v]
  intro j a b
  rw [prodS u,prodS v,a (.inr (Sle.mp b)),e j (Sle.mp b)]

theorem label_eq (y : Chart k f) (t : Indices M T) (h : N M)
    (e : ∀ j, j < m → profile k f G E n T b d z j i r u = profile k f G E n T b d z j i s u) :
    label k f G E n T b d u m h z r i = label k f G E n T b d u m h z s i := by
  funext p
  unfold label image wave
  apply congrArg num
  apply prod_congr (spokeI _ _ (rowI (traceAtD y G E n t b d r i u) _) _)
    (spokeI _ _ (rowI (traceAtD y G E n t b d s i u) _) _)
  intro j a
  unfold spoke traceAt
  rw [e j a]

def Approx (B : Real M → Real M → Z M) (F : Real M → Real M) (k : N M) :=
  Thin (fun r => B r ≠ B (F r)) k

theorem image_approx (ad : AD M) (y : Chart k f) (G : M.obj) (E : Real M) (n : N M)
    (t : Indices M T) (b d : N M) (u : Real M) (m h z a : N M) :
    ∃ (l : N M) (F : Real M → Real M), SignalD M F ∧
      (∀ r s, Agree r s l → F r = F s) ∧
      Approx (composite k f G E n T b d u m h z) F a := by
  let J := fun p r => profile k f G E n T b d z (lo (hi p)) (lo p) r u = hi (hi p)
  have v : ChoiceDef M J := fun i r =>
    (profileD y G E n t b d (Num.const _) i.hi.lo i.lo r (RV.const _)).eq i.hi.hi
  obtain ⟨l,F,w,p,q⟩ := finite_approx ad v (cp n (cp m (S z))) a
  refine ⟨l,F,w,p,q.sub ?_⟩
  intro r e g
  apply e
  funext x
  apply sumEq ((labels y G E n t b d u m h z r).atReal x)
    ((labels y G E n t b d u m h z (F r)).atReal x)
  intro i t₀
  apply congrFun _ x
  apply label_eq y t
  intro j v
  let a₀ := profile k f G E n T b d z j i r u
  have l : a₀ < S z := ltS.mpr (bounded y G E n t b d u z r i j)
  have j₀ : cp j a₀ < cp m (S z) := cp_lt (llt (monoL _ (.inr v)) (strictR _ l))
  have o := g (cp i (cp j a₀)) (cp_lt (llt (monoL _ (.inr t₀)) (strictR _ j₀)))
  simp only [J,lo_cp,hi_cp] at o
  exact (o.mp rfl).symm

end Switch
end IU222FO.Decode
