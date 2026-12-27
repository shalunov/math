import IU222PenaltyAE
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


open Directions
variable {G : M.obj} {x C E u v : Real M} {f g : Fn M}
    {J₀ L T₀ U₀ V₀ : N M → Real M → N M} {W : Stream M} {h : N M}

def priced (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (J : N M → Real M → N M) (o d : N M) (g : Fn M) (r : Real M)
    (i : N M) (W : Stream M) (j c m z : N M) :=
  Nonzero d (unword (g j)) →
    Dist (traceAt k f G E n J o d r i (unword (g j))) W z m ≤ weighted c (square z)

theorem pricedD (y : Chart k f) (G : M.obj) (E : Real M) (n : N M) (t : Indices M J₀)
    (o : N M) (p : Chart d g) (r : Real M) (i : N M) (w : StreamD M W)
    {j c m z : Γ → N M} (e : Num A j) (a : Num A c) (l : Num A m) (b : Num A z) :
    D A (fun x => priced k f G E n J₀ o d g r i W (j x) (c x) (m x) (z x)) := by
  let v := unwordD ((FnV.fixed p.1).call e)
  exact (directionD d v).imp ((distD y G E n t o d w (RV.const r) (Num.const i) v b l).le
    (weightedD a (weightedD b b)))

theorem price_cap (y : Chart k f) (t : Indices M J₀) (p : Chart d g) (w : StreamD M W)
    (e : ∀ v, Nonzero d v → Close (traceAt k f G E n J₀ o d r i v) W) :
    ∃ c, ∀ m, ∃ a, ∀ z, a ≤ z → ∀ j, j < pow d →
      priced k f G E n J₀ o d g r i W j c m z := by
  let B := priced k f G E n J₀ o d g r i W
  let R := fun j c => ∀ m, ∃ a, ∀ z, a ≤ z → B j c m z
  have s : SeqDef M R := by
    intro Γ A j c l q
    let m := (Num.norm (V.last A)).up.up
    let a := (Num.norm (V.last A.up)).up
    let z := Num.norm (V.last A.up.up)
    exact D.allN (D.exN (D.allN ((a.le z).imp
      (pricedD y G E n t o p r i w l.up.up.up q.up.up.up m z))))
  have up : ∀ j a b, a ≤ b → R j a → R j b := by
    intro j a b l h m
    obtain ⟨u,v⟩ := h m
    exact ⟨u,fun _ z g => ll (v _ z g) (wt_monoL _ l)⟩
  have h : ∀ j, j < pow d → ∃ c, R j c := by
    intro j _
    by_cases a : Nonzero d (unword (g j))
    · obtain ⟨c,x⟩ := e _ a
      refine ⟨c,fun m => ?_⟩
      obtain ⟨b,v⟩ := x m
      exact ⟨b,fun _ t _ => v _ t⟩
    exact ⟨0,fun _ => ⟨0,fun _ _ v => (a v).elim⟩⟩
  obtain ⟨c,v⟩ := finite_ceiling s up (pow d) h
  refine ⟨c,fun m => ?_⟩
  let R₀ := fun j a => ∀ z, a ≤ z → B j c m z
  have q : SeqDef M R₀ := by
    intro Γ A j a x z
    let b := Num.norm (V.last A)
    exact D.allN ((z.up.le b).imp (pricedD y G E n t o p r i w x.up (Num.const _) (Num.const _) b))
  obtain ⟨a,u⟩ := finite_ceiling q (fun _ _ _ e l _ v => l _ (ll e v)) (pow d)
    (fun _ l => v _ l m)
  exact ⟨a,fun _ j _ t => u _ t _ j⟩

end Stopping
end IU222FO.Decode
