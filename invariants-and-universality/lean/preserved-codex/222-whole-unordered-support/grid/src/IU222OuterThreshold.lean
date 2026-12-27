import IU222Contradict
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

def apartAt (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (u : Real M) (h m z : N M) (s r : Real M) :=
  ∃ i, i < n ∧ ∀ j, j < n → weighted (threshold n h) (Decode.square z) <
    Dist (traceAt k f G E n T b d r i u) (traceAt k f G E n T b d s j u) z m

theorem apartD (y : Chart k f) (G : M.obj) (E : Real M) (n : N M) (t : Indices M T)
    (b d : N M) (u : Real M) (h : N M)
    {m z : Γ → N M} {s r : Γ → Real M} (a : Num A m) (w : Num A z) (e : RV A s) (p : RV A r) :
    IU823FO.D A (fun x => apartAt k f G E n T b d u h (m x) (z x) (s x) (r x)) := by
  let i := Num.norm (V.last A)
  let j := Num.norm (V.last A.up)
  apply D.exN; apply D.and (i.lt (Num.const _))
  apply D.allN; apply D.imp (j.lt (Num.const _))
  exact (weightedD (Num.const _) (weightedD w.up.up w.up.up)).lt (pairCostD y G E n t b d
    p.up.up i.up (RV.const _) e.up.up j (RV.const _) w.up.up a.up.up)

def holds (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (u : Real M) (h a : N M) (s r : Real M) :=
  ∀ m, a ≤ m → ∀ z, a ≤ z → apartAt k f G E n T b d u h m z s r

theorem holdsD (y : Chart k f) (G : M.obj) (E : Real M) (n : N M) (t : Indices M T)
    (b d : N M) (u : Real M) (h : N M)
    {a : Γ → N M} {s r : Γ → Real M} (v : Num A a) (e : RV A s) (p : RV A r) :
    IU823FO.D A (fun x => holds k f G E n T b d u h (a x) (s x) (r x)) := by
  let m := Num.norm (V.last A)
  let z := Num.norm (V.last A.up)
  exact D.allN ((v.up.le m).imp (D.allN ((v.up.up.le z).imp
    (apartD y G E n t b d u h m.up z e.up.up p.up.up))))

theorem outer_cut (ad : AD M) (y : Chart k f) (t : Indices M T)
    (e : ∀ s, AE M (fun r => ∃ a, holds k f G E n T b d u h a s r)) :
    ∃ a, Thin (fun s => ¬Thin (fun r => ¬holds k f G E n T b d u h a s r) (S 1)) (S 1) := by
  let Q := fun a s => Thin (fun r => ¬holds k f G E n T b d u h a s r) (S 1)
  have q : ChoiceDef M Q := by
    intro Γ A a s i v
    exact thinD (Q:=fun x r => ¬holds k f G E n T b d u h (a x) (s x) r) (Num.const _)
      (holdsD y G E n t b d u h i.up.up v.up.up (RV.view (V.last _))).neg
  have w (a a' : N M) (g : a ≤ a') (s r : Real M)
      (p : holds k f G E n T b d u h a s r) : holds k f G E n T b d u h a' s r :=
    fun _ i _ j => p _ (ll g i) _ (ll g j)
  apply shrink_to_empty ad (F:=fun i r => ¬Q i r) (fun i r => (q i r).neg)
  · exact fun i j l s x g => x (g.sub (fun r a b => a (w i j l s r b)))
  intro s v
  have a : ChoiceDef M (fun i r => holds k f G E n T b d u h i s r) :=
    fun i r => holdsD y G E n t b d u h i (RV.const _) r
  obtain ⟨i,c⟩ := rare_late ad a (fun i j l => w i j l s) (e s) (S 1)
  exact v i c

end Switch
end IU222FO.Decode
