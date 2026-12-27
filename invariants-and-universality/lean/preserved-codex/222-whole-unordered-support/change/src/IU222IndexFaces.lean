import IU222MaximalIndex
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


variable {T : N M → Real M → N M} {P : N M → Real M → Prop}

structure FixedFace (G : M.obj) (E : Real M) (n b d : N M)
    (P : N M → Real M → Prop) : Prop where
  coded : ChoiceDef M P
  edits : ∀ r i, Safe E r → i < n → ∀ m w,
    P i r ↔ P (mate G n r (change m w r) i) (change m w r)
  skew : ∀ r i, Safe E r → i < n → ∀ p q, p < d → q < d → p ≠ q →
    let t := shear b d p q 0 r
    P i r ↔ P (mate G n r t i) t

def Project (F : Real M → N M → N M → Prop) (d i : N M) (r : Real M) :=
  ∀ s, Nonzero d s → F r i (Cyl s d)

theorem self_inverse (ne : p ≠ q) (s : Real M) :
    elementary p q (elementary p q s) = s := by
  by_cases h : bit s q = 1
  · have v : bit (toggleBit p s) q = 1 := by rw [toggled,ite_eq_right (Ne.symm ne),h]
    simp only [elementary,ite_eq_left h,ite_eq_left v,toggle_twice]
  simp only [elementary,ite_eq_right h]

theorem fixed_project (h : InvariantEvent G E n b d F) : FixedFace G E n b d (Project F d) where
  coded := by
    intro Γ A i r a v
    let s := RV.view (V.last A)
    let j := Num.norm (V.last A.up)
    have z : D A.up (fun x => Nonzero d (view M x.2)) :=
      D.exN ((j.lt (Num.const _)).and ((bitD s.up j).eq (Num.const _)))
    exact D.allR (z.imp (h.1 v.up a.up (cylD s (Num.const _))))
  edits := by
    intro r i z y m w
    exact ⟨fun u s l => (h.2.1 r i z y m w s l).mp (u s l),
      fun u s l => (h.2.1 r i z y m w s l).mpr (u s l)⟩
  skew := by
    intro r i z y p q e l ne
    constructor
    · intro u s v
      have w := (nonzero_elem l ne s).mpr v
      have f := (h.2.2 _ _ z y p q e l ne _ w).mp (u _ w)
      rwa [self_inverse ne] at f
    intro u s v
    exact (h.2.2 _ _ z y p q e l ne _ v).mpr (u _ ((nonzero_elem l ne s).mpr v))

theorem face_law (ad : AD M) (o : Obstruction x n G C E)
    (p : FixedFace G E n b d P) :
    AE M (fun r => ∃ i, i < n ∧ P i r) ∨ AE M (fun r => ¬∃ i, i < n ∧ P i r) := by
  let Q := fun r => Safe E r ∧ ∃ i, i < n ∧ P i r
  have q : Region M Q := by
    intro Γ A r a
    let i := Num.norm (V.last A)
    exact (clearD acts _ a).and (D.exN ((i.lt (Num.const _)).and (p.coded i a.up)))
  have h (r t : Real M) (e : TailEq r t) : Q r → Q t := by
    obtain ⟨m,w,rfl⟩ := one_change e
    rintro ⟨z,i,u,v⟩
    have g := safe_edge x z (commandAt m 0 0 0 w)
    rw [act_prefix] at g
    exact ⟨g.2,_,(matching o g.1 u).1,(p.edits _ _ z u m w).mp v⟩
  rcases tail_zero_one ad q h with l|l
  · exact .inl (l.imp fun _ => And.right)
  exact .inr ((l.both (safe_code ad o.small).1).imp fun _ w v => w.1 ⟨w.2,v⟩)

end Directions
end IU222FO.Decode
