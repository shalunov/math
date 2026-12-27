import IU222LiftedTranslation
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


theorem some_zero (M : Model.{u}) (ad : AD M) : AE M (fun r => ∃ i : N M, bit r i = 0) := by
  have z : Region M (fun r => ∃ i : N M, bit r i = 0) := by
    intro Γ A r v
    exact D.exN ((bitD v.up (Num.norm (V.last A))).eq (Num.const _))
  apply (raw_law ad z).mpr
  intro m
  let P := fun r => Agree r (tag m) m
  have q : Region M P := fun v => agreeD v (RV.const _) (Num.const _)
  have s : Local m P := fun _ _ e h i y => (e i y).symm.trans (h i y)
  have w : IU821FO.Card (fun j => j = Cyl (tag m) m) 1 := by
    apply IU821FO.Card.insert (P:=fun _ => False) (n:=0)
      (IU821FO.Card.zero (fun _ => id)) (x:=Cyl (tag m) m) id
    exact fun _ => ⟨Or.inr,fun u => u.resolve_left id⟩
  have g := (size_card q m).subset w (by
    rintro _ ⟨r,rfl,t⟩
    exact cyl_eq t)
  apply (thin_of_size q s (stretch_mono m g)).sub
  intro r v i y
  rw [tag_bit,ite_eq_left y]
  exact (bit_cases r i).resolve_left (fun f => v ⟨i,f⟩)

theorem column_zero (ad : AD M) (b : N M) (h : p < d) :
    AE M (fun r => ∃ i, bit r (site b d i p) = 0) := by
  let f := fun i => site b d i p
  have u : Inside f := graph_exists
    (siteD (Num.const _) (Num.const _) (Num.norm (V.root M)) (Num.const _))
  have t : Injects f := fun i j e => (block_site h b i).symm.trans
    ((congrArg (block b d) e).trans (block_site h b j))
  apply (reindex_ae u t (some_zero M ad)).imp
  rintro r ⟨i,e⟩
  exact ⟨i,(reindex_bit u r i).symm.trans e⟩

theorem carry_reset (h : bit r (site b d j p) = 0) (e : j < i) :
    carry b d p p 0 r i = 0 := by
  refine D.ind (r:=fun i => j < i → carry b d p p 0 r i = 0) ?_ ?_ ?_ i e
  · let i := Num.norm (V.root M)
    exact ((Num.const _).lt i).imp ((carryD (Num.const _) (Num.const _) (Num.const _)
      (Num.const _) (Num.const _) (RV.const _) i).eq (Num.const _))
  · intro v; exact (lt0 _ v).elim
  intro a u v
  rw [carry_s,feed,ite_eq_left rfl]
  rcases ltS.mp v with e|e
  · subst a
    rw [h,ripple]
    split
    · rfl
    simp [bx]
  rw [u e]
  simp [ripple,bx]

theorem translate_tail (l : p < d) (h : bit r (site b d j p) = 0) :
    TailEq r (shear b d p p 0 r) := by
  refine ⟨baseAt b d (S j),fun i v => ?_⟩
  have u : j < block b d i := (split_lt _ _).resolve_right (fun e =>
    nlt (ll (base_mono b d (Sle.mpr (ltS.mpr e))) v)
      (block_spec (llt (zle _) l) b i).1)
  rw [shear_bit,output]
  split
  · rw [delta,feed,ite_eq_left rfl,carry_reset h u,show bx (0:N M) 0 = 0 by simp [bx],bxc _ 0]
    exact ((show bx (0:N M) _ = _ from ite_eq_left rfl).trans (bit_bool _ _)).symm
  rfl

end Directions
end IU222FO.Decode
