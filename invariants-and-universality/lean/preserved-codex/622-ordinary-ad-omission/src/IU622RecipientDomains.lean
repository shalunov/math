import IU622ProductOmission
open IU16410 IU823FO Classical IU622F
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622Join
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

variable {H : IU622.Data (native M) .hc} {L : IU622.Data (native M) .tagged}
variable {P K X Y U : M.obj}

theorem disjoint_domains (h : Both H L P K X Y U) :
    ∀ d, M.mem d X → ¬M.mem d Y := by
  have a := h.2.2.1
  have e := h.2.2.2.2.2.2.2
  intro d hx hy
  obtain ⟨i,x,B,hi,u,b,rfl⟩ := (a.2.2.2.2.2.1 _).mp hx
  obtain ⟨j,y,C,_,v,c,q⟩ := (a.2.2.2.2.2.2.1 _).mp hy
  obtain ⟨rfl,rfl⟩ := op_inj q
  have eq := ((row_exact H hi).mp b).symm.trans ((row_exact H hi).mp c)
  have t : M.mem y H.C := a.2.2.2.1 _ v
  have z : M.mem y (rowClass H i x) := by
    rw [eq]
    exact (mem_rowClass _ _ _ _).mpr ⟨t,(H.equivalences i hi).1 _ t⟩
  exact e i x y hi u v ((mem_rowClass _ _ _ _).mp z).2

/-- Exact pointwise product and perfect-domain types for both original
families. The graph domains X and Y are the original tagged restrictions. -/
theorem recipient_domains (h : Both H L P K X Y U) (rows : L.κ = H.κ) :
    Perfect M L.C P ∧ Perfect M L.C K ∧
    IU622.Restriction (native M) L.E L.C L.κ P X ∧
    IU622.Restriction (native M) L.E L.C L.κ K Y ∧
    ToProduct M L.κ L.C X ∧ ToProduct M L.κ L.C Y := by
  have o := h.2.2.2.1
  have c : L.C = H.C := M.ext _ _ (fun t => (L.cantor t).trans (H.cantor t).symm)
  refine ⟨copy_perfect L.cantor o.1,copy_perfect L.cantor o.2.1,o.2.2.2.2.2.1,
    o.2.2.2.2.2.2.1,?_⟩
  rw [rows,c]
  have p := h.2.2.2.2.1
  exact ⟨has_product p h.2.2.2.2.2.1,has_product p h.2.2.2.2.2.2.1⟩

theorem recipient_cancel (h : Both H L P K X Y U) (rows : L.κ = H.κ)
    (d : ToProduct M L.κ L.C L.D) :
    (native M).Equinum X L.D ∧ (L.κ ≠ M.empty → (native M).Equinum Y L.D) := by
  obtain ⟨_,_,_,_,a,b⟩ := recipient_domains h rows
  exact cardinal_transfer L d a (fun _ => b)

/-- This statement uses the explicit moving-tag alternative from §6.2.1(v).
It does not assert any implication between the five §6.2.1 hypotheses. -/
theorem qomit_joint_moving (H : IU622.Data (native M) .hc)
    (L : IU622.Data (native M) .tagged) (rows : L.κ = H.κ) (rels : L.E = H.E)
    (ad : AD M) :
    ∃ P K X Y, Perfect M H.C P ∧ Perfect M H.C K ∧
      Omission H P K X Y ∧ Omission L P K X Y ∧ L.D = H.D ∧
      (∀ d, M.mem d X → ¬ M.mem d Y) ∧
      ToProduct M L.κ L.C X ∧ ToProduct M L.κ L.C Y ∧
      (Moving L → (native M).Equinum X L.D ∧
        (L.κ ≠ M.empty → (native M).Equinum Y L.D)) := by
  obtain ⟨P,K,X,Y,U,h,d,_,_,a,b⟩ := joint_product_omission H L rows rels ad
  obtain ⟨_,_,_,_,p,k⟩ := recipient_domains h rows
  refine ⟨P,K,X,Y,h.1,h.2.1,h.2.2.1,h.2.2.2.1,d,disjoint_domains h,p,k,?_⟩
  intro upper
  have c : L.C = H.C := M.ext _ _ (fun t => (L.cantor t).trans (H.cantor t).symm)
  unfold Moving at upper
  rw [rows,c,d] at upper
  rw [d]
  exact ⟨a.mpr upper,fun _ => b.mpr upper⟩

end IU622Join
