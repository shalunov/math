import IU222DualGate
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

theorem index_eq (q : N M) (l : delay q ≤ m) :
    plus (delay q) i = m ↔ i = IU823FO.cut m (delay q) := by
  obtain ⟨j,rfl⟩ := IU821FO.apart l
  rw [cut_plus]
  exact ⟨fun e => by rw [← cut_plus (delay q) i,e,cut_plus],fun h => h ▸ rfl⟩

theorem dual_next (q p m : N M) (s : Real M) :
    dual q p (S m) s =
      if tap q p m ∧ bit s m = 1 then toggleBit (IU823FO.cut m (delay q)) (dual q p m s)
      else dual q p m s := by
  apply Real.by_bit; intro i
  rw [dual_bit,dualBit,apply_ite (fun x => bit x i),toggled,dual_bit,dualBit]
  by_cases z : plus (delay q) i = m
  · have l : delay q ≤ m := z ▸ leP _ _
    have d := (index_eq q l).mp z
    rw [z,ite_eq_left d]
    rcases bit_cases s m with c|c <;> rcases bit_cases s i with v|v <;>
      by_cases t : tint m = p <;>
      simp [tap,l,t,c,v,bx,IU823FO.bool,nz,Ne.symm nz,next,nlt (refl m)]
  have e : plus (delay q) i < S m ↔ plus (delay q) i < m :=
    ⟨fun t => (ltS.mp t).resolve_left z,fun t => ltS.mpr (.inr t)⟩
  rw [e]
  by_cases l : tap q p m ∧ bit s m = 1
  · rw [ite_eq_left l,ite_eq_right (fun g => z ((index_eq q l.1.1).mpr g))]
  rw [ite_eq_right l]

theorem toggle_sign (u : i < m) (r s : Real M) :
    chi m r (toggleBit i s) = if bit r i = 1 then -chi m r s else chi m r s := by
  have d : Inside (fun j : N M => j) := graph_exists (Num.norm (V.root _))
  have h := change_sign (a:=s) (b:=toggleBit i s) (r:=i) d (fun _ _ e => e)
    (toggled i s) r m
  have e : member m r (fun j => j) i ↔ bit r i = 1 :=
    ⟨fun ⟨_,_,l,z⟩ => z ▸ l,fun l => ⟨i,u,l,rfl⟩⟩
  rwa [e] at h

end Switch
end IU222FO.Decode
