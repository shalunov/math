import YuOrbitCode

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

open Exit
theorem select_map (dc : DC M) {T g : Real M → Real M}
    (t : RealMap T) (m : RealMap g) : RealMap (fun x => selected (T x) (g x)) := by
  have h := (((input dc).comp dc t).leastTail dc ((input dc).comp dc m)).realMap
  simpa only [view_eq] using h

theorem Y_implies_U (dc : DC M) (y : Yu M) : Uniform M := by
  obtain ⟨g,m,d,z⟩ := y
  intro L E P e p
  obtain ⟨T,t,_,q⟩ := positive_trees dc (P₀:=L.Section P) p.borel
  obtain ⟨F,_,_,_,_,b,h,a⟩ := e.orbit dc t
  let H := array F T
  let v := fun x => selected (T x) (g (H x))
  have vm : RealMap v := select_map dc t (b.thenMap dc m)
  have ok (i) (l : M.mem i L.X) : M.mem (M.ordered i (v (L.name i)).v) P ∧
      degree (v (L.name i)) = degree (g (H (L.name i))) := by
    obtain ⟨⟨_,_,s,c⟩,u⟩ := q _ (p.positive l)
    obtain ⟨r,_,w⟩ := first_tail (h (L.name i)) s c (z _)
    obtain ⟨j,k,n,o⟩ := u _ r
    obtain rfl := L.injective _ _ k l n
    exact ⟨o,(degree_eq _ _).mpr w⟩
  refine ⟨v,vm,L.graph_of_map vm,fun i l => (ok i l).1,?_⟩
  intro i j l k w
  exact (ok _ l).2.trans ((d _ _ (a _ _ ⟨i,j,l,k,rfl,rfl,w⟩)).trans (ok _ k).2.symm)

theorem random_uniform (M : Model.{u}) (dc : DC M) :
    (Yu M ↔ Uniform M) ∧ (Yu M → BTest M) :=
  ⟨⟨Y_implies_U dc,U_implies_Y dc⟩,Y_implies_B dc⟩

end IU8114.Transport
