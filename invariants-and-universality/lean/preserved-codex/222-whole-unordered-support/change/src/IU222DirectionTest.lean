import IU222DirectionCollapse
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


structure Fixed (G : M.obj) (E : Real M) (n b d : N M)
    (F : Real M → N M → N M → Prop) : Prop where
  coded : Flags M F
  edits : ∀ r i, Safe E r → i < n → ∀ m w s,
    F r i (Cyl s d) ↔ F (change m w r) (mate G n r (change m w r) i) (Cyl s d)
  skew : ∀ r i, Safe E r → i < n → ∀ p q, p < d → q < d → p ≠ q → ∀ s,
    let t := shear b d p q 0 r
    F r i (Cyl s d) ↔ F t (mate G n r t i) (Cyl (elementary p q s) d)

theorem same_move (o : Obstruction x n G C E) (h : Edge x E r u)
    (w : ∀ i, i < n → ∀ z, F r i (Cyl z d) ↔ F u (mate G n r u i) (Cyl z d))
    (e : Same F n d r s t) : Same F n d u s t := by
  intro i l
  let j := mate G n u r i
  have y : j < n := (matching o h.rev l).1
  have z := ((w j y s).symm.trans (e _ y)).trans (w j y t)
  unfold j at z
  rwa [inverse_match o h.rev l] at z

theorem one_change (h : TailEq r u) : ∃ m w, u = change m w r := by
  obtain ⟨m,L⟩ := h
  obtain ⟨w,_,y,_⟩ := prefix_transitive m r u
  refine ⟨m,w,Real.by_bit (fun i => ?_)⟩
  rcases split_lt i m with h|h
  · exact (y i h).symm
  rw [← L _ h]
  exact (zero_bit (by rw [clip_bit,ite_eq_right (nlt h)])).symm

theorem stable_test (o : Obstruction x n G C E) (f : Fixed G E n b d F)
    (w : TailEq r u) (a : Safe E r ∧ Same F n d r s t) :
    Safe E u ∧ Same F n d u s t := by
  obtain ⟨m,z,rfl⟩ := one_change w
  have v := safe_edge x a.1 (commandAt m 0 0 0 z)
  rw [act_prefix] at v
  exact ⟨v.2,same_move o v.1 (fun i l => f.edits _ _ a.1 l m z) a.2⟩

theorem tail_zero_one (ad : AD M) {P : Real M → Prop} (p : Region M P)
    (h : ∀ r t, TailEq r t → P r → P t) : AE M P ∨ AE M (fun r => ¬ P r) := by
  let Q := fun t => P (IU222FO.row M t M.empty)
  have e : D (base M) Q := p (by unfold IU222FO.row; fu)
  have v := zero_one_of_ad M ad (finite_countable (single_fin M M.empty)) Q e (by
    intro r t _ _ w
    obtain ⟨m,u⟩ := w _ (single_mem.mpr rfl)
    exact ⟨h _ _ ⟨m,u⟩,h _ _ ⟨m,fun i l => (u i l).symm⟩⟩)
  exact v.imp_right (fun z => Null.subset z (fun _ _ e => not_not.mp e))

theorem ae_act (ad : AD M) {P : Real M → Prop} (p : Region M P)
    (u : AE M P) (a : N M) : AE M (fun r => P (act a r)) := by
  have d : SignalD M (act a) := fun v => acts (Num.const a) v
  exact (raw_law (P:=fun r => P (act a r)) ad (fun r => p (d r))).mpr fun i =>
    cofinal_thin (act_levels a) d ((raw_law ad p).mp u i)

end Directions
end IU222FO.Decode
