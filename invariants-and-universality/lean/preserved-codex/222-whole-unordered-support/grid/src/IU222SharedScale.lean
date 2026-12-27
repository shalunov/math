import IU222ControlSoft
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


theorem common3 (a b c : N M) : ∃ i, 0 < i ∧ a ≤ i ∧ b ≤ i ∧ c ≤ i := by
  let s := plus a (plus b c)
  have t : s ≤ S s := .inr (next _)
  exact ⟨S s,ltS.mpr (zle _),ll (leP _ _) t,
    ll (leP _ _) (ll (leQ _ _) t),ll (leQ _ _) (ll (leQ _ _) t)⟩

theorem bank_control (ad : AD M) (o : Obstruction x n G C E) (y : Chart k f) (p : n ≤ pow k)
    (t : Indices M T) (b : N M) (g₀ : Chart d g) (v : 0 < d) (a i : N M) :
    AE M (Control k f G E n T b d (bank d a i)) :=
  gate_control ad o y p t b a g₀ v
    (ll (leP d i) (ll (leP _ _) (.inr (next _))))

theorem simultaneous_scale (ad : AD M) (o : Obstruction x n G C E) (y : Chart k f)
    (p : n ≤ pow k) (t : Indices M T) (b : N M) (g₀ : Chart d g) (v : 0 < d)
    (a : N M) (u : Real M) :
    ∃ c, 0 < c ∧
      (∀ j, j < eight M → BoundAt k f G E n T b d u a (bank d 0) j c) ∧
      (∀ j, j < eight M → BoundAt k f G E n T b d u a (bank d 1) j c) ∧
      (∀ j, j < baseDelay d → BoundAt k f G E n T b d u a toggleBit j c) := by
  have J (i) := scale_family ad y t u a (eight M) (bankD d i) (bank_control ad o y p t b g₀ v i)
  obtain ⟨j₀,r₀⟩ := J 0
  obtain ⟨j₁,r₁⟩ := J 1
  obtain ⟨j₂,r₂⟩ := scale_family ad y t u a (baseDelay d) (flickD M)
    (fun i => toggle_control ad o y p t b i g₀ v)
  obtain ⟨c,w,h,k,l⟩ := common3 j₀ j₁ j₂
  exact ⟨c,w,fun i z => bound_up h (r₀ i z),fun i z => bound_up k (r₁ i z),
    fun i z => bound_up l (r₂ i z)⟩

theorem soft_cut (ad : AD M) (o : Obstruction x n G C E) (y : Chart k f)
    (p : n ≤ pow k) (t : Indices M T) (b : N M) (g₀ : Chart d g) (v : 0 < d)
    (a : N M) (u : Real M) :
    ∃ h, 0 < h ∧ ∀ m, ∃ j, ∀ z, j ≤ z → 0 < z →
      let B := composite k f G E n T b d u m h z
      let R := cap n (levelNorm m (weighted h z) z m)
      (∀ i, i = 0 ∨ i = 1 → Soft m a R B (eight M) (bank d i)) ∧
      Soft m a R B (baseDelay d) toggleBit := by
  obtain ⟨c,r,w,g,l⟩ := simultaneous_scale ad o y p t b g₀ v a u
  obtain ⟨h,v₀,η⟩ := calibrate a c
  refine ⟨h,v₀,fun m => ?_⟩
  obtain ⟨j₀,x₀⟩ := soft_family ad o y t v₀ r η m (bankD d 0)
    (fun i => gate_symmetry x (plus d i) 0) w
  obtain ⟨j₁,x₁⟩ := soft_family ad o y t v₀ r η m (bankD d 1)
    (fun i => gate_symmetry x (plus d i) 1) g
  obtain ⟨j₂,x₂⟩ := soft_family ad o y t v₀ r η m (flickD M) (toggle_symmetry x) l
  obtain ⟨j,_,h₀,h₁,h₂⟩ := common3 j₀ j₁ j₂
  refine ⟨j,fun z u e => ⟨?_,x₂ z (ll h₂ u) e⟩⟩
  rintro _ (rfl|rfl)
  · exact x₀ z (ll h₀ u) e
  exact x₁ z (ll h₁ u) e

end Switch
end IU222FO.Decode
