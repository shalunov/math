import IU222Fine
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


theorem reach_steady (y : Chart k f) (t : Indices M T) (u : Real M)
    (a : Control k f G E n T b d F r) :
    ∃ c, steady k f G E n T b d u r (F r) c := by
  let J := fun i c => ∀ m, ∃ j, ∀ z, j ≤ z → fine k f G E n T b d u r (F r) i c m z
  have j : SeqDef M J := by
    intro Γ A i c p q
    let m := Num.norm (V.last A)
    let b₀ := Num.norm (V.last A.up)
    let z := Num.norm (V.last A.up.up)
    exact D.allN (D.exN (D.allN ((b₀.up.le z).imp
      (fineD y G E n t b d u (RV.const _) (RV.const _) p.up.up.up q.up.up.up m.up.up z))))
  have g : ∀ i, i < n → ∃ c, J i c := by
    intro i l
    obtain ⟨c,e⟩ := a.2.2 i l
    refine ⟨c,fun m => ?_⟩
    obtain ⟨b,v⟩ := e m
    exact ⟨b,fun _ q => v _ q u⟩
  have h : ∀ i b c, b ≤ c → J i b → J i c := by
    intro i a c p w m
    obtain ⟨b,e⟩ := w m
    exact ⟨b,fun _ l => ll (e _ l) (wt_monoL _ p)⟩
  obtain ⟨c,v⟩ := finite_ceiling j h n g
  refine ⟨c,a.1,a.2.1,fun m => ?_⟩
  let P := fun i j => ∀ z, j ≤ z → fine k f G E n T b d u r (F r) i c m z
  have b₀ : SeqDef M P := by
    intro Γ A i j p q
    let z := Num.norm (V.last A)
    exact D.allN ((q.up.le z).imp (fineD y G E n t b d u (RV.const _) (RV.const _)
      p.up (Num.const _) (Num.const _) z))
  obtain ⟨l,q⟩ := finite_ceiling b₀ (fun _ _ _ s w _ z => w _ (ll s z)) n
    (fun i l => v i l m)
  exact ⟨l,fun _ h i x => q i x _ h⟩

variable {Y₀ : N M → Real M → Real M}

def BoundAt (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (u : Real M) (a : N M)
    (Y : N M → Real M → Real M) (i c : N M) :=
  Thin (fun r => ¬steady k f G E n T b d u r (Y i r) c) (S (S a))

theorem bound_up (p : c ≤ h) (v : BoundAt k f G E n T b d u a Y₀ i c) :
    BoundAt k f G E n T b d u a Y₀ i h :=
  Thin.sub v (fun _ g e => g (steady_up p e))

theorem scale_family (ad : AD M) (y : Chart k f) (t : Indices M T)
    (u : Real M) (a l : N M) (v : Actions M Y₀)
    (e : ∀ i, AE M (Control k f G E n T b d (Y₀ i))) :
    ∃ c, ∀ i, i < l → BoundAt k f G E n T b d u a Y₀ i c := by
  have q : SeqDef M (BoundAt k f G E n T b d u a Y₀) := by
    intro Γ A i c p x
    let r := RV.view (V.last A.up)
    exact thinD (Q:=fun t₀ r => ¬steady k f G E n T b d u r (Y₀ (i t₀) r) (c t₀))
      (Num.const _) (steadyD y G E n t b d u r (v p.up.up r) x.up.up).neg
  refine finite_ceiling q (fun _ _ _ h => bound_up h) l ?_
  intro i _
  let J := fun c r => steady k f G E n T b d u r (Y₀ i r) c
  have j : ChoiceDef M J :=
    fun c r => steadyD y G E n t b d u r (v (Num.const i) r) c
  exact rare_late ad j (fun _ _ h _ => steady_up h)
    ((e i).imp (fun _ h => reach_steady y t u h)) _

end Switch
end IU222FO.Decode
