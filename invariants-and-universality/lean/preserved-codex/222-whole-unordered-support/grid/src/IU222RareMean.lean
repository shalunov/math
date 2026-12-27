import IU222FamilyFar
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


theorem rare (p : Region M P) (l : Local m P) (a : Thin P k) :
    volume k * mass m (weight P) ≤ volume m := by
  obtain ⟨U,u,v⟩ := a
  obtain ⟨V,e⟩ := mark_set (fun _ w => Mark U k w)
    (markD (RV.const _) (Num.const _) (Num.norm (V.root M)).hi)
  have w : Envelop P V := by
    intro r h
    obtain ⟨y,z,t⟩ := v _ h
    exact ⟨y,(e _ _).mpr z,t⟩
  obtain ⟨i,b⟩ := (unit_spec p m).1 V w
  have t : charge V 0 i = charge U k i := by
    have r : IU821FO.Hit V 0 i = IU821FO.Hit U k i := by
      funext i; simp only [IU821FO.Hit,e]
    rw [charge,r]; rfl
  unfold Reaches at b
  rw [units_local p l,t] at b
  have q := nle.mpr (ll (stretch_mono k b) (by
    rw [stretch_swap]
    exact stretch_mono m ((bound_iff U k).mp u i)))
  simp only [num_stretch] at q
  rw [massSize p l]
  apply cancel_le (vol_pos i)
  unfold volume
  grind

theorem weight_bound (p : Region M P) (l : Local m P) (a : Thin P 1) :
    2 * mass m (weight P) ≤ volume m := by
  have e := rare p l a
  rw [show (1:N M) = S 0 from rfl,volS,vol0] at e
  grind

theorem large_mean (t : ZR A₀) (v : Flat m A₀) (h : 0 ≤ R)
    (p : ∀ r, 0 ≤ A₀ r) (e : Thin (fun r => ¬ R ≤ H * A₀ r) 1) (y : 0 ≤ H) :
    volume m * R ≤ 2 * H * mass m A₀ := by
  let L := fun r => ¬ R ≤ H * A₀ r
  have a : Region M L := fun r =>
    ((ZV.const R).le ((ZV.const H).mul (t r))).neg
  have b : Local m L := fun r s d => by unfold L; rw [v r s d]; exact fun j => j
  have q := mul_le_mul_of_nonneg_left (weight_bound a b e) h
  have z := massLe m (zrC R) (((zrC H).mul t).add ((zrC R).mul (weightR a))) (by
    intro r
    by_cases l : L r
    · rw [weight,one_yes l]; have := mul_nonneg y (p r); grind
    rw [weight,one_no l]; unfold L at l; grind)
  rw [massC,massAdd _ ((zrC _).mul t) ((zrC _).mul (weightR a)),
    massMul _ t,massMul _ (weightR a)] at z
  grind

end Switch
end IU222FO.Decode
