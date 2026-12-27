import IU222FamilyEnergy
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


theorem matched_error (o : Obstruction x n G C E) (a : Edge x E r s)
    (v : 0 < n) (x : Family B) (y : Family D) (u : 0 ≤ H)
    (e : ∀ i, i < n → H * energy m (fun p => B i p - D (mate G n r s i) p) ≤ R) :
    H * energy m (fun p => Σₜ n B p - Σₜ n D p) ≤ num n * num n * R := by
  let W := fun i p => B i p - D (mate G n r s i) p
  have j : Family (fun i => D (mate G n r s i)) :=
    fun _ _ _ _ i p => y (mateD G n (RV.const _) (RV.const _) i) p
  have w : Family W := fun _ _ _ _ i p => (x i p).sub (j i p)
  have q : Σₜ n W = fun p => Σₜ n B p - Σₜ n D p := by
    funext p
    have h := sumAdd n (w.atReal p) (j.atReal p)
    rw [sumEq ((w.atReal p).add (j.atReal p)) (x.atReal p)
      (fun i _ => by unfold W; grind),mate_sum o a (y.atReal p)] at h
    change sum n (fun i => W i p) = sum n (fun i => B i p) - sum n (fun i => D i p)
    grind
  rw [← q]
  exact energy_bound m v w u e

def composite (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (v : Real M) (m h z : N M) (r : Real M) :=
  Σₜ n (label k f G E n T b d v m h z r)

theorem compositeD (y : Chart k f) (G : M.obj) (E : Real M) (n : N M) (t : Indices M T)
    (b d : N M) (v : Real M) (m h z : N M) :
    ZRR (composite k f G E n T b d v m h z) := by
  intro Γ A r s u l
  exact sumD (F:=fun x i => label k f G E n T b d v m h z (r x) i (s x))
    (Num.const _) (labelD y G E n t b d v m h z u.up (Num.norm (V.last _)) l.up)

def delta (m : N M) (F : Real M → Real M → Z M) (r s : Real M) :=
  energy m (fun p => F r p - F s p)

theorem actual_near (o : Obstruction x n G C E) (a : Edge x E r s)
    (y : Chart k f) (t : Indices M T) (v : 0 < n) (w : 0 < h) (l : 0 < z)
    (e : ∀ i, i < n → Dist (traceAt k f G E n T b d r i u)
      (traceAt k f G E n T b d s (mate G n r s i) u) z m ≤ weighted c (Decode.square z)) :
    num h * num h * delta m (composite k f G E n T b d u m h z) r s ≤
      num n * num n * (4 * num c * levelNorm m (weighted h z) z m) := by
  apply matched_error o a v (labels y G E n t b d u m h z r)
    (labels y G E n t b d u m h z s) (IU863.Labels.Walsh.square _)
  intro i p
  exact near_estimate w l (traceAtD y G E n t b d r i u) (traceAtD y G E n t b d s _ u)
    (bounded y G E n t b d u z r i) (bounded y G E n t b d u z s _) (e i p)

end Switch
end IU222FO.Decode
