import IU222Directions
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


theorem next_leg (a : Symmetric d R) (e : R s t) (y : bit s q = 1) (z : bit t q = 0)
    (l : q < d) (v : bit u q = 1) (g : R s u) (h : p < d) (k : p ≠ q) :
    R s (toggleBit p u) := by
  have w := a.moves h l k g
  rw [elementary,ite_eq_left y,elementary,ite_eq_left v] at w
  exact a.chain (toggled_edge a e y z h l k) w

theorem fill_face (a : Symmetric d R) (e : R s t) (y : bit s q = 1) (z : bit t q = 0)
    (l : q < d) (v : bit u q = 1) : R s u := by
  let H := fun p => ∃ r, R s r ∧ bit r q = 1 ∧ Agree r u p
  have c : D (base M) (fun t => H (asN M t)) := by
    let r := RV.view (V.last (base M))
    exact D.exR ((a.coded (RV.const _) r).and (((bitD r (Num.const _)).eq (Num.const _)).and
      (agreeD r (RV.const _) (Num.norm (V.root _)).up)))
  have h : ∀ p, p ≤ d → H p := by
    intro p
    apply D.ind (r:=fun i => i ≤ d → H i) _ _ _ p
    · exact ((Num.norm (V.root _)).le (Num.const _)).imp c
    · exact fun _ => ⟨s,a.refl (fun _ _ => rfl),y,fun i t => (lt0 i t).elim⟩
    intro i w g
    obtain ⟨r,j,b,f⟩ := w (ll (.inr (next _)) g)
    by_cases m : bit r i = bit u i
    · refine ⟨r,j,b,fun k h => ?_⟩
      rcases ltS.mp h with rfl|x
      · exact m
      exact f k x
    have ne : i ≠ q := fun k => m (by rw [k,b,v])
    refine ⟨toggleBit i r,next_leg a e y z l b j (Sle.mp g) ne,
      by rw [toggled,ite_eq_right (Ne.symm ne),b],fun k h => ?_⟩
    rcases ltS.mp h with rfl|x
    · rw [toggled,ite_eq_left rfl]
      rcases bit_cases r k with o|o <;> rcases bit_cases u k with w|w <;>
        simp [o,w,bx,IU823FO.bool,nz] at m ⊢
    rw [toggled,ite_eq_right (fun z => ir _ (z ▸ x)),f _ x]
  obtain ⟨r,w,_,h⟩ := h d (refl _)
  exact a.chain w (a.refl h)

theorem leave_face (a : Symmetric d R) (e : R s t) (y : bit s q = 1) (z : bit t q = 0)
    (l : q < d) (v : Nonzero d u) : R s u := by
  rcases bit_cases u q with w|w
  · obtain ⟨j,h,f⟩ := v
    have ne : q ≠ j := fun k => nz (f.symm.trans (k ▸ w))
    have b : bit (toggleBit q u) q = 1 := by rw [toggled,ite_eq_left rfl,w]; simp [bx]
    have g := fill_face a e y z l b

    let v₀ := toggleBit q (tag 0)
    have t₀ : bit v₀ q = 1 := by
      rw [toggled,ite_eq_left rfl,tag_bit,ite_eq_right (lt0 _)]
      simp [bx]
    have t₁ : bit v₀ j = 0 := by
      rw [toggled,ite_eq_right (Ne.symm ne),tag_bit,ite_eq_right (lt0 _)]
    have A := fill_face a e y z l t₀
    have c := a.moves l h ne (a.chain (a.swap A) g)
    have k : bit (toggleBit q u) j = 1 := by rw [toggled,ite_eq_right (Ne.symm ne),f]
    rw [elementary,ite_eq_right (by rw [t₁]; exact Ne.symm nz),elementary,
      ite_eq_left k,toggle_twice] at c
    exact a.chain A c
  exact fill_face a e y z l w

end Directions
end IU222FO.Decode
