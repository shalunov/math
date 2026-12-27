import IU222LowModes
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


open IU225.PackedProgram
theorem toggle_le (i : N M) (r : Real M) : TLe (toggleBit i r) r := by
  let v := TLe.refl r
  let z := Tests.eq (Computes.ident (o:=bit r)) (Computes.kon i)
  have h := Computes.ifz z (v.bx (Computes.kon 1)) v
  apply h.cong
  intro j
  rw [toggled]
  by_cases e : j = i <;> simp [e,nz]

theorem toggle_symmetry (x : Real M) (i : N M) : Symmetry x (toggleBit i) := by
  refine ⟨fun r => toggleD (Num.const _) r,fun _ r s => ⟨?_,toggle_flat i r s⟩,
    toggle_inv i,fun r => ?_⟩
  · intro e
    have u := toggle_flat i _ _ e
    rwa [toggle_inv,toggle_inv] at u
  have v := toggle_le i (toggleBit i r)
  rw [toggle_inv] at v
  exact (degree_eq _ _).mpr ⟨join_le (join_l _ _) (v.trans (join_r _ _)),
    join_le (join_l _ _) ((toggle_le i r).trans (join_r _ _))⟩

theorem toggle_lag (i b d : N M) : Lag (toggleBit i) b d := by
  intro j r s _ a _
  unfold diffAt
  rw [toggled,toggled]
  split
  · exact xor_drop _ _ _
  rfl

theorem toggle_control (ad : AD M) (o : Obstruction x n G C E) (h : Chart k f) (l : n ≤ pow k)
    (t : Indices M T) (b i : N M) (w : Chart d g) (v : 0 < d) :
    AE M (Control k f G E n T b d (toggleBit i)) :=
  control ad (toggle_symmetry x i) o h l t (toggle_lag i b d) w v

theorem mass_sub (m : N M) (c : ZR A₀) (e : ZR B₀) :
    mass m (fun x => A₀ x - B₀ x) = mass m A₀ - mass m B₀ := by
  have t := massAdd m (c.sub e) e
  rw [massEq m (G:=A₀) (fun x => by grind)] at t
  grind

theorem coeff_sub (c : ZR A₀) (e : ZR B₀) (m : N M) (s : Real M) :
    coeff m (fun x => A₀ x - B₀ x) s = coeff m A₀ s - coeff m B₀ s := by
  unfold coeff
  rw [← mass_sub _ (c.mul (chiR m s)) (e.mul (chiR m s))]
  exact massEq _ fun x => by grind

theorem flip_coeff (c : ZR A₀) (v : Flat m A₀) (l : i < m) (s : Real M) :
    coeff m (fun x => A₀ (toggleBit i x)) s =
      (if bit s i = 1 then -1 else 1) * coeff m A₀ s := by
  have d : ZR (fun r => A₀ (toggleBit i r)) := fun _ _ _ r => c (toggleD (Num.const i) r)
  have a : Flat m (fun x => A₀ (toggleBit i x) * chi m s x) :=
    fun r t u => by dsimp only; rw [v _ _ (toggle_flat i r t u),chi_flat _ _ _ _ u]
  unfold coeff
  rw [← massPerm (T:=toggleBit i) (fun _ _ _ r => toggleD (Num.const i) r)
    (toggle_inv _) (toggle_flat _) (d.mul (chiR m s)) a,← massMul _ (c.mul (chiR m s))]
  apply massEq
  intro x
  rw [toggle_inv,toggle_sign l]
  split <;> grind

end Switch
end IU222FO.Decode
