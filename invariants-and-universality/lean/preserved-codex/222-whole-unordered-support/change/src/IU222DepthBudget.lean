import IU222ErrorTree
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {x W r : Real M} {l h n k : N M} {c : M.obj}

theorem exit_inc (x W : Real M) (k l n : N M) :
    ∀ h r, ExitTree x W k l h n r → ExitTree x W k l h (S n) r := by
  apply D.ind (r:=fun n => ∀ h r, ExitTree x W k l h n r → ExitTree x W k l h (S n) r) _ _ _ n
  · let i := (Num.norm (V.root M)).up.up
    let h := (Num.norm (V.last (base M))).up
    let r := RV.view (V.last (base M).up)
    exact D.allN (allR ((exitD x W k l h i r).imp (exitD x W k l h i.s r)))
  · intro h r
    rw [exit_zero,exit_s]; exact Or.inl
  intro t a h r
  rw [exit_s x W k l h (S t),exit_s x W k l h t]
  exact Or.imp id (crowd_up (exitRegion _ _ _ _ _ _) (exitRegion _ _ _ _ _ _) (a _))

theorem exit_grows {m : N M} (v : n ≤ m) :
    ExitTree x W k l h n r → ExitTree x W k l h m r := by
  obtain ⟨t,rfl⟩ := IU821FO.apart v
  intro z
  apply D.ind (r:=fun t => ExitTree x W k l h (plus n t) r) _ _ _ t
  · exact exitD x W k l (Num.const _) ((Num.const _).add (Num.norm (V.root M))) (RV.const _)
  · rwa [p0]
  intro t e; rw [ps]; exact exit_inc _ _ _ _ _ _ _ e

/-- A failure of the single-step bound on an actual internally
iterated error event, with one fixed signed family. -/
def Pressure (x W : Real M) (k l : N M) :=
  ∃ h n, Thin (ExitTree x W (S k) l (S h) n) k ∧
    ¬ Thin (Crowded l (ExitTree x W (S k) l (S h) n)) (S k)

theorem depth_budget (x : Real M) (u : Bound W (S (S k))) (e : ¬Pressure x W k l) (n : N M) :
    ∀ h, Thin (ExitTree x W (S k) l h n) k := by
  apply D.ind (r:=fun n => ∀ h, Thin (ExitTree x W (S k) l h n) k) _ _ _ n
  · apply D.allN
    apply thinD (Num.const _)
    exact exitD x W (S k) l (Num.norm (V.last (base M))).up.up
      (Num.norm (V.root M)).up.up.up (RV.view (V.last _))
  · intro h; rw [exit_zero]; exact relax (avoid_thin x u h) (.inr (next _))
  intro i a h
  rw [exit_s]
  exact (avoid_thin x u h).either (byContradiction fun z => e ⟨h,i,a _,z⟩)

theorem whole_not_thin (M : Model.{u}) : ¬ Thin (fun _ : Real M => True) 1 := by
  intro z
  have t := thin_units sureD z
  rw [units_local (P:=fun _ => True) sureD (fun _ _ _ => id)] at t
  have g := (level_count (1 : N M)).subset (size_card (P:=fun _ => True) sureD 1) (by
    rintro _ ⟨r,u⟩; exact ⟨r,u,trivial⟩)
  have e := ll g t
  change stretch 1 (S 0) ≤ (1:N M) at e
  rw [stretch_s,stretch_zero,show (1:N M) = S 0 from rfl,ps,p0] at e
  exact nlt e (next _)

end IU222FO.Decode
