import IU222ObstructionPosterior
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q R U : Real M → Prop} {G : M.obj} {x C E : Real M} {f : Fn M}
  {T : N M → Real M → N M} {n k a b d j : N M}

theorem mass_iff_under (p : Region M P) (q : Region M Q) (a b : N M) :
    MassLE P Q a b ↔ Under (timesCost a (units P)) (timesCost b (units Q)) :=
  ⟨mass_under,fun ⟨m,v⟩ => massLE_of_error p q m v⟩

theorem ratio_transport (p : Region M P) (q : Region M Q) (r : Region M R)
    (u : Region M U) (l : SameCost (units P) (units R)) (v : SameCost (units Q) (units U))
    (a b : N M) : ratio P Q a b ↔ ratio R U a b := by
  suffices e : (¬ratio P Q a b ↔ ¬ratio R U a b) from
    ⟨fun h => byContradiction fun z => e.mpr z h,fun h => byContradiction fun z => e.mp z h⟩
  change MassLE P Q b a ↔ MassLE R U b a
  rw [mass_iff_under p q,mass_iff_under r u]
  exact ⟨fun h => (l.2.scale b).trans (h.trans (v.1.scale a)),
    fun h => (l.1.scale b).trans (h.trans (v.2.scale a))⟩

theorem cylinder_agreement (r s : Real M) (j : N M) :
    InCyl s (Cyl r j) ↔ Agree r s j :=
  ⟨agreeCyl,fun h => (own _ _).transfer (by rwa [Cyl,lo_tab])⟩

theorem digit_test_iff (X : Real M → Real M) (r s : Real M) (b d j : N M)
    (h : InCyl (X s) (Cyl r (baseAt b d j))) :
    digitTest X (digitQuery b d j (digitWord b d j r)) s ↔
      Agree r (X s) (baseAt b d (S j)) := by
  simp only [digitTest,digitQuery,lo_cp,hi_cp,Digit]
  exact eq_comm.trans (digit_eq (agreeCyl h))

theorem forward_cost (ad : AD M) (o : Obstruction x n G C E) (h : Chart k f)
    (l : n ≤ pow k) (a : N M) (q : Region M Q)
    (e : ∀ r, P r ↔ Domain k f n E r ∧ Q (lifted k f G n a r)) :
    SameCost (units P) (units (fun r => Domain k f n E r ∧ Q r)) := by
  rw [show P = _ from funext fun r => propext (e r)]
  exact adjacent_cost (lifted_law ad o h l q a)

theorem cell_transport (ad : AD M) (o : Obstruction x n G C E) (h : Chart k f)
    (l : n ≤ pow k) (t : Indices M T) (a m : N M) (u : AtLevel (act a) m)
    (s : Real M) (v : N M) :
    let P := Domain k f n E
    let X := residual k
    let Y := observe k f (received G T)
    let Z := observe k f (shifted G n a T)
    SameCost (units (Cell P X Z (Cyl s m) v)) (units (Cell P X Y (Cyl (act a s) m) v)) := by
  intro P X Y Z
  have c := tagged_change o h t a
  let Q := fun r => InCyl (X r) (Cyl (act a s) m) ∧ InCyl (Y r) v
  have q : Region M Q := fun r =>
    (inCylD (c.input r) (Num.const _)).and (inCylD (c.left r) (Num.const _))
  apply forward_cost ad o h l a q
  intro r
  apply and_congr_right
  intro g
  unfold Q
  have z : X (lifted k f G n a r) = act a (X r) := (lift_fields o h l g a).2.1
  have e : Z r = Y (lifted k f G n a r) := observed_lift o h l T a r g
  rw [z,e,cylinder_agreement,cylinder_agreement,u]

end IU222FO.Decode
