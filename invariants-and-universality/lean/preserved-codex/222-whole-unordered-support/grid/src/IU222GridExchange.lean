import IU222RareSmall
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


def diffSq (B : Real M → Real M → Z M) (r s p : Real M) :=
  (B r p - B s p) * (B r p - B s p)

theorem diffD (v : ZRR B₀₀) {r s p : Γ → Real M} (x : RV A r) (y : RV A s) (z : RV A p) :
    ZV A (fun t => diffSq B₀₀ (r t) (s t) (p t)) :=
  let h := (v x z).sub (v y z); h.mul h

theorem innerD (v : ZRR B₀₀) (l : N M) : ZRR (fun s p => mass l (fun r => diffSq B₀₀ s r p)) := by
  intro Γ A s p x y
  exact massD (F:=fun t r => diffSq B₀₀ (s t) r (p t)) l
    (diffD v x.up (sampleD l (Num.norm (V.last _))) y.up)

theorem spreadD (v : ZRR B₀₀) (l : N M) :
    ZR (fun p => spread l (fun r => B₀₀ r p)) := by
  intro Γ A p u
  exact massD (F:=fun t r => mass l (fun s => diffSq B₀₀ r s (p t))) l
    (innerD v l (sampleD l (Num.norm (V.last _))) u.up)

theorem width_swap (v : ZRR B₀₀) (l m : N M) :
    width l m B₀₀ = mass m (fun p => spread l (fun s => B₀₀ s p)) := by
  unfold width
  rw [← massSwap (deltaD m v) l l]
  refine Eq.trans ?_ (massSwap (innerD v l) l m)
  apply massEq
  intro r
  exact massSwap (B:=fun s p => diffSq B₀₀ r s p)
    (fun _ _ _ _ s p => diffD v (RV.const _) s p) l m

def Actions (M : Model.{u}) (Y : N M → Real M → Real M) :=
  ∀ ⦃Γ : Type u⦄ ⦃A : Ctx M Γ⦄ ⦃i : Γ → N M⦄ ⦃r : Γ → Real M⦄,
    Num A i → RV A r → RV A (fun t => Y (i t) (r t))

variable {Y₀ : N M → Real M → Real M}

def costs (l : N M) (B : Real M → Real M → Z M) (Y : N M → Real M → Real M) (i : N M)
    (p : Real M) := energy l (jump (fun r => B r p) (Y i))

theorem costsD (v : ZRR B₀₀) (l : N M) (j : Actions M Y₀) : Family (costs l B₀₀ Y₀) := by
  intro Γ A i p a b
  let x := sampleD l (Num.norm (V.last A))
  exact massD (F:=fun t r => diffSq B₀₀ r (Y₀ (i t) r) (p t)) l
    (diffD v x (j a.up x) b.up)

theorem costs_swap (v : ZRR B₀₀) (l m : N M) (j : Actions M Y₀) (i : N M) :
    mass m (costs l B₀₀ Y₀ i) = mass l (fun r => delta m B₀₀ r (Y₀ i r)) :=
  (massSwap (B:=fun r p => diffSq B₀₀ r (Y₀ i r) p)
    (fun _ _ _ _ r p => diffD v r (j (Num.const i) r) p) l m).symm

def bank (d p : N M) (j : N M) := gate (plus d j) p

theorem bankD (d p : N M) : Actions M (bank d p) :=
  fun _ _ _ _ i r => gateD ((Num.const _).add i) (Num.const _) r

theorem flickD (M : Model.{u}) : Actions M (@toggleBit M) := fun _ _ _ _ i r => toggleD i r

end Switch
end IU222FO.Decode
