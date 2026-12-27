import IU222ControlScale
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


variable {Y₀ : N M → Real M → Real M}

def Lagging (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (u : Real M)
    (Y : N M → Real M → Real M) (c m i j : N M) (r : Real M) :=
  steady k f G E n T b d u r (Y i r) c ∧ ¬settled k f G E n T b d u r (Y i r) c m j

theorem laggingD (y : Chart k f) (G : M.obj) (E : Real M) (n : N M)
    (t : Indices M T) (b d : N M) (u : Real M) (v : Actions M Y₀)
    (c m : N M) {i j : Γ → N M} {r : Γ → Real M}
    (p : Num A i) (q : Num A j) (x : RV A r) :
    IU823FO.D A (fun s => Lagging k f G E n T b d u Y₀ c m (i s) (j s) (r s)) :=
  (steadyD y G E n t b d u x (v p x) (Num.const _)).and
    (settledD y G E n t b d u x (v p x) (Num.const _) (Num.const _) q).neg

theorem anti_lag (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (u : Real M)
    (Y : N M → Real M → Real M) (c m i : N M) :
    AntitoneR (Lagging k f G E n T b d u Y c m i) :=
  fun _ _ h _ v => ⟨v.1,fun e => v.2 (fun _ q => e _ (ll h q))⟩

theorem grid_family (ad : AD M) (y : Chart k f) (G : M.obj) (E : Real M) (n : N M)
    (t : Indices M T) (b d : N M) (u : Real M) (v : Actions M Y₀) (c m l a : N M) :
    ∃ j, ∀ i, i < l → Thin (Lagging k f G E n T b d u Y₀ c m i j) (S (S a)) := by
  let J := Lagging k f G E n T b d u Y₀ c m
  let P := fun i j => Thin (J i j) (S (S a))
  have p : SeqDef M P := by
    intro Γ A i j h x
    exact thinD (Q:=fun s => J (i s) (j s)) (Num.const _)
      (laggingD y G E n t b d u v c m h.up.up x.up.up (RV.view (V.last _)))
  apply finite_ceiling p (fun i _ _ e q => Thin.sub q (anti_lag _ _ _ _ _ _ _ _ _ _ _ _ i _ _ e))
  intro i _
  have g : ChoiceDef M (J i) := fun j r => laggingD y G E n t b d u v c m (Num.const _) j r
  apply shrink_to_empty ad g (anti_lag _ _ _ _ _ _ _ _ _ _ _ _ i)
  intro r h
  obtain ⟨b,z⟩ := (h 0).1.2.2 m
  exact (h b).2 z

theorem calibrate (a c : N M) :
    ∃ h, 0 < h ∧ volume a * num c ≤ num h * num h := by
  let h := S (weighted (pow a) c)
  have g : num h = volume a * num c + 1 := by rw [ns,nweight]; rfl
  have b := nn (weighted (pow a) c)
  rw [nweight] at b
  have p : 1 ≤ num h := by unfold volume at g; grind
  have w := mul_le_mul_of_nonneg_left p (nn h)
  exact ⟨h,ltS.mpr (zle _),by grind⟩

end Switch
end IU222FO.Decode
