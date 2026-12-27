import IU222IndexFaces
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

def Within (T : N M → Real M → N M) (P : N M → Real M → Prop)
    (j i : N M) (r : Real M) := T i r = j ∧ P i r

theorem within_fix (h : FixedIndex G E n b d T) (p : FixedFace G E n b d P) (j : N M) :
    FixedFace G E n b d (Within T P j) where
  coded := fun i r => ((h.1 i r).eq (Num.const _)).and (p.coded i r)
  edits := fun r i w l m v => and_congr (by rw [h.2.1 _ _ w l m v]) (p.edits r i w l m v)
  skew := fun r i w l a q y z e => and_congr (by rw [h.2.2 _ _ w l a q y z e])
    (p.skew r i w l a q y z e)

theorem opposite_face (p : FixedFace G E n b d P) :
    FixedFace G E n b d (fun i r => ¬P i r) where
  coded := fun i r => (p.coded i r).neg
  edits := fun r i w l m v => not_congr (p.edits r i w l m v)
  skew := fun r i w l a q y z e => not_congr (p.skew r i w l a q y z e)

def extendIndex (T : N M → Real M → N M) (P : N M → Real M → Prop)
    (k i : N M) (r : Real M) := if P i r then k else T i r

theorem extend_fixed (h : FixedIndex G E n b d T) (p : FixedFace G E n b d P) (k : N M) :
    FixedIndex G E n b d (extendIndex T P k) := by
  refine ⟨fun i r => Num.cond (p.coded i r) (Num.const _) (h.1 i r),?_,?_⟩
  · intro r i w l m v
    unfold extendIndex
    simp only [p.edits r i w l m v,h.2.1 _ _ w l m v]
  intro r i w l a q y z e
  dsimp only [extendIndex]
  rw [propext (p.skew r i w l a q y z e),h.2.2 _ _ w l a q y z e]

theorem no_extend (ad : AD M) (h : FixedIndex G E n b d T)
    (u : AE M (HitsAll T n k)) (w : ¬Achieved G E n b d (S k))
    (p : FixedFace G E n b d P) (z : AE M (fun r => ∃ i, i < n ∧ P i r))
    (y : AE M (fun r => ∀ i, i < n → P i r → T i r < k →
        ∃ j, j < n ∧ T j r = T i r ∧ ¬ P j r)) : False := by
  have g := extend_fixed h p k
  apply w
  refine ⟨_,g,(raw_law ad (hitsD g.1 _ _)).mp ?_⟩
  apply (u.both (z.both y)).imp
  rintro r ⟨c,⟨i,l,e⟩,v⟩ a m
  rcases ltS.mp m with rfl|t
  · exact ⟨i,l,ite_eq_left e⟩
  obtain ⟨j,f,q⟩ := c _ t
  by_cases o : P j r
  · obtain ⟨s,b,a,n⟩ := v j f o (by rwa [q])
    exact ⟨s,b,(ite_eq_right n).trans (a.trans q)⟩
  exact ⟨j,f,(ite_eq_right o).trans q⟩

end Directions
end IU222FO.Decode
