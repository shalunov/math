import IU222DualStep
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

theorem gate_chi (q p m : N M) (s r : Real M) :
    chi m s (gate q p r) = chi m (dual q p m s) r := by
  refine D.ind (r:=fun m => chi m s (gate q p r) = chi m (dual q p m s) r) ?_ ?_ ?_ m
  · let m := Num.norm (V.root M)
    exact (chiD m (RV.const _) (RV.const _)).eq
      (chiD m (dualD (Num.const _) (Num.const _) m (RV.const _)) (RV.const _))
  · rw [chi0,chi0]
  intro m h
  rw [chiS,chiS,h]
  simp only [negbit,dual_end,gate_bit,lagBit]
  rw [dual_next]
  by_cases t : tap q p m
  · rw [ite_eq_left t]
    rcases bit_cases s m with u|u
    · simp [u,Ne.symm nz]
    rw [ite_eq_left (show tap q p m ∧ bit s m = 1 from ⟨t,u⟩),chi_comm m (toggleBit _ _),
      toggle_sign (tap_before t).2.1,chi_comm m r]
    rcases bit_cases r m with a|a <;> rcases bit_cases r (IU823FO.cut m (delay q)) with b|b <;>
      simp [a,b,u,bx,IU823FO.bool,nz,Ne.symm nz] <;> grind
  simp [t]

theorem gate_coeff (d : ZR A₀) (a : Flat m A₀) (q p : N M) (s : Real M) :
    coeff m (fun x => A₀ (gate q p x)) s = coeff m A₀ (dual q p m s) := by
  have u : MapR M (gate q p) := fun _ _ _ r => gateD (Num.const _) (Num.const _) r
  have f : Flat m (fun x => A₀ x * chi m (dual q p m s) x) :=
    fun r t v => by dsimp only; rw [a _ _ v,chi_flat _ _ _ _ v]
  unfold coeff
  rw [← massPerm u (gate_invol _ _) (fun _ _ e => gate_agree q p e)
    (d.mul (chiR m (dual q p m s))) f]
  apply massEq
  intro x
  rw [gate_chi,dual_invol]

end Switch
end IU222FO.Decode
