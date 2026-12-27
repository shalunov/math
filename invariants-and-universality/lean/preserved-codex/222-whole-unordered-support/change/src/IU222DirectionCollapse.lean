import IU222DirectionFlags
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


theorem collision (f : Flags M F) (r : Real M) (v : pow (S n) < pow d) :
    ∃ s t q, Same F n d r s t ∧ Nonzero d s ∧ Nonzero d t ∧
      q < d ∧ bit s q = 1 ∧ bit t q = 0 := by
  apply byContradiction
  intro bad
  let h := fun j => Cyl (marks F n d r (unword j)) (S n)
  have a : Inside h := graph_exists (cylD (marksD f _ _ (RV.const r)
    (unwordD (Num.norm (V.root M)))) (Num.const _))
  apply nlt ((level_count d).le (level_count (S n)) a (fun _ _ => ⟨_,rfl⟩) ?_) v
  rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩ e
  let x := unword (Cyl s d)
  let y := unword (Cyl t d)
  obtain ⟨m,w⟩ := read_marks f (n:=n) (d:=d) (r:=r) (s:=x) (t:=y) (cyl_agree e)
  have z : Agree x y d := by
    intro i l
    rcases bit_cases x i with b|b <;> rcases bit_cases y i with c|c
    · exact b.trans c.symm
    · have u : Nonzero d y := ⟨i,l,c⟩
      exact (bad ⟨y,x,i,fun j h => (w j h).symm,u,m.mpr u,l,c,b⟩).elim
    · have u : Nonzero d x := ⟨i,l,b⟩
      exact (bad ⟨x,y,i,w,u,m.mp u,l,b,c⟩).elim
    exact b.trans c.symm
  have g := cyl_eq z
  unfold x y at g
  rwa [← cyl_eq (agreeCyl (unword_cyl (Cyl s d))),← cyl_eq (agreeCyl (unword_cyl (Cyl t d)))] at g

theorem collapse (f : Flags M F) (v : pow (S n) < pow d)
    (a : Symmetric d (Same F n d r)) : ∀ s t, Nonzero d s → Nonzero d t → Same F n d r s t := by
  obtain ⟨s,t,q,h,_,_,l,y,z⟩ := collision f r v
  intro u w i j
  exact a.chain (a.swap (leave_face a h y z l i)) (leave_face a h y z l j)

end Directions
end IU222FO.Decode
