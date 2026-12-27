import IU222DirectionComponents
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


def High (k : N M) (r s : Real M) := ∀ i, k ≤ i → bit r i = bit s i

def padOnes (k : N M) (r : Real M) := patch (Cyl (tag k) k) r

theorem pad_low (h : i < k) (r : Real M) : bit (padOnes k r) i = 1 := by
  rw [padOnes,patch_bit,Cyl,lo_tab,ite_eq_left h,look_tab (bitIn _) h,bit_bool,tag_bit,
    ite_eq_left h]

theorem pad_high (k : N M) (r : Real M) : High k (padOnes k r) r := by
  intro i w
  rw [padOnes,patch_bit,Cyl,lo_tab,ite_eq_right (nlt w)]

theorem carry_pulse (h : p < d) (z : bit r (site b d j p) = 0) (i : N M) :
    carry b d p p 0 (padOnes (site b d j p) r) i =
      if i ≤ j then 1 else 0 := by
  let y := padOnes (site b d j p) r
  refine D.ind (r:=fun i => carry b d p p 0 y i = if i ≤ j then 1 else 0) ?_ ?_ ?_ i
  · let i := Num.norm (V.root M)
    exact (carryD (Num.const _) (Num.const _) (Num.const _) (Num.const _)
      (Num.const _) (RV.const _) i).eq
        (Num.cond (i.le (Num.const _)) (Num.const _) (Num.const _))
  · rw [carry_zero,ite_eq_left rfl,ite_eq_left (zle _)]
  intro i a
  rw [carry_s,feed,ite_eq_left rfl,a]
  rcases split_lt i j with l|l
  · have e : bit y (site b d i p) = 1 := pad_low (tll (before h b l) (leP _ _)) _
    rw [ite_eq_left (.inr l),ite_eq_left (Sle.mpr l),e]
    simp [ripple,bx,IU823FO.bool,nz]
  rw [ite_eq_right (fun t => nlt l (Sle.mp t))]
  rcases l with l|l
  · subst i
    have e : bit y (site b d j p) = 0 := (pad_high _ _ _ (refl _)).trans z
    rw [ite_eq_left (refl _),e]
    simp [ripple,bx,IU823FO.bool,nz]
  rw [ite_eq_right (fun t => nlt t l)]
  simp [ripple,bx]

theorem pulse_high (h : p < d) (z : bit r (site b d j p) = 0)
    (e : bit s (site b d j p) = 1) (v : High (S (site b d j p)) r s) :
    High (site b d j p) (shear b d p p 0 (padOnes (site b d j p) r)) s := by
  intro i l
  rcases l with l|l
  · subst i
    rw [shear_site h,pad_high _ _ _ (refl _),z,delta,feed,ite_eq_left rfl,
      carry_pulse h z,ite_eq_left (refl _),e]
    simp [bx,IU823FO.bool,nz]
  rw [← v _ (Sle.mpr l),shear_bit,output]
  rw [pad_high _ _ _ (.inr l)]
  split
  · next u =>
      have q : ¬block b d i ≤ j := by
        intro w
        have A : i ≤ site b d j p := ll (.inl u) (monoL _ (base_mono b d w))
        exact nlt A l
      rw [delta,feed,ite_eq_left rfl,carry_pulse h z,ite_eq_right q,
        show bx (0:N M) 0 = 0 by simp [bx],bxc _ 0]
      exact (show bx (0:N M) _ = _ from ite_eq_left rfl).trans (bit_bool _ _)
  rfl

end Directions
end IU222FO.Decode
