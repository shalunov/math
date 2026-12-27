import IU222DirectionCoherence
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


def InvariantEvent (G : M.obj) (E : Real M) (n b d : N M)
    (F : Real M → N M → N M → Prop) : Prop :=
  Flags M F ∧
  (∀ r i, Safe E r → i < n → ∀ m w s, Nonzero d s →
    (F r i (Cyl s d) ↔ F (change m w r) (mate G n r (change m w r) i) (Cyl s d))) ∧
  ∀ r i, Safe E r → i < n → ∀ p q, p < d → q < d → p ≠ q → ∀ s, Nonzero d s →
    let t := shear b d p q 0 r
    F r i (Cyl s d) ↔ F t (mate G n r t i) (Cyl (elementary p q s) d)

theorem nonzero_move (z : Agree s t d) (h : Nonzero d s) : Nonzero d t := by
  obtain ⟨i,l,u⟩ := h
  exact ⟨i,l,(z i l).symm.trans u⟩

theorem nonzero_elem (l : q < d) (ne : p ≠ q) (s : Real M) :
    Nonzero d (elementary p q s) ↔ Nonzero d s := by
  by_cases h : bit s q = 1
  · have v : bit (elementary p q s) q = 1 := by
      rw [elementary,ite_eq_left h,toggled,ite_eq_right (Ne.symm ne),h]
    exact ⟨fun _ => ⟨q,l,h⟩,fun _ => ⟨q,l,v⟩⟩
  rw [elementary,ite_eq_right h]

def restrictDir (F : Real M → N M → N M → Prop) (d : N M) (r : Real M) (i w : N M) :=
  Nonzero d (unword w) ∧ F r i w

theorem restrict_eq (F : Real M → N M → N M → Prop) (d : N M) (r s : Real M) (i : N M) :
    restrictDir F d r i (Cyl s d) ↔ Nonzero d s ∧ F r i (Cyl s d) := by
  let g := agreeCyl (unword_cyl (Cyl s d))
  exact and_congr ⟨nonzero_move (rev g),nonzero_move g⟩ Iff.rfl

theorem fix_restriction (a : InvariantEvent G E n b d F) : Fixed G E n b d (restrictDir F d) where
  coded := by
    intro Γ A r i w z u v
    let j := Num.norm (V.last A)
    exact (D.exN ((j.lt (Num.const _)).and
      ((bitD (unwordD v.up) j).eq (Num.const _)))).and (a.1 z u v)
  edits := by
    intro r i h l m w s
    rw [restrict_eq,restrict_eq]
    exact and_congr_right (a.2.1 _ _ h l _ _ _)
  skew := by
    intro r i h l p q e y t s
    dsimp only
    rw [restrict_eq,restrict_eq,nonzero_elem y t]
    exact and_congr_right (a.2.2 _ _ h l p q e y t s)

/-- The flag may be defined only on nonzero differences. In the
larger internal width it forgets the direction on one common event. -/
theorem direction_free (ad : AD M) (o : Obstruction x n G C E)
    (a : InvariantEvent G E n b d F) (l : pow (S n) < pow d) :
    AE M (fun r => ∀ s t, Nonzero d s → Nonzero d t → Same F n d r s t) := by
  let f := fix_restriction a
  apply ((safe_code ad o.small).1.both (coherent_ae ad o f)).imp
  intro r y s t h v i q
  have u := collapse f.coded l (symmetric_at o f y.1 y.2) s t h v i q
  rwa [restrict_eq,restrict_eq,and_iff_right h,and_iff_right v] at u

end Directions
end IU222FO.Decode
