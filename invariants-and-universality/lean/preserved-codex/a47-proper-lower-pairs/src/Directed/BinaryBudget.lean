import Directed.RootMarginal
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

theorem branch_cases (v : Agree X Y m) :
    Agree X Y (S m) ∨ Agree (Energy.flip m X) Y (S m) := by
  by_cases e : bit X m = bit Y m
  · left
    intro i l
    rcases ltS.mp l with rfl|r
    · exact e
    exact v _ r
  right
  intro i l
  rw [Energy.flip_bit]
  rcases ltS.mp l with rfl|r
  · rw [ite_eq_left rfl]
    rcases bit_cases X i with h|h <;> rcases bit_cases Y i with t|t <;>
      simp [h,t,Energy.other] at e ⊢
  rw [ite_eq_right (ne_of_lt r)]
  exact v i r

/-- At depth n a binary history costs n dyadic exponents. -/
theorem union_branches {A₀ : Real M → Real M → Prop} (d : BiRegion M A₀)
    (l : ∀ x y, Agree x y n → ∀ z, A₀ x z → A₀ y z)
    (v : ∀ x, Thin (A₀ x) (plus k n)) :
    Thin (fun z => ∃ x, A₀ x z) k := by
  let B₀ := fun m x z => ∃ y, Agree x y m ∧ A₀ y z
  have u : Precision B₀ := by
    intro Γ A _ _ _ i x z
    apply D.exR
    let y := RV.view (V.last A)
    exact (agreeD x.up y i.up).and (d y z.up)
  let L₀ := fun i => ∀ m, plus m i = n → ∀ x, Thin (B₀ m x) (plus k m)
  have a : LocalPred M L₀ := by
    intro Γ A _ i
    apply D.allN
    let m := Num.norm (V.last A)
    apply ((m.add i.up).eq (Num.const n)).imp
    apply allR
    let x := RV.view (V.last A.up)
    apply coverD ((Num.const k).add m.up)
    exact u m.up.up.up x.up.up (RV.view (V.last _))
  have e : L₀ 0 := by
    intro m y x
    rw [p0] at y
    subst m
    apply (v x).sub
    rintro z ⟨y,p,q⟩
    exact l _ _ (fun _ s => (p _ s).symm) _ q
  have r (i) (a : L₀ i) : L₀ (S i) := by
    intro m y x
    rw [ps,←sp] at y
    have t := a _ y
    rw [ps] at t
    apply ((t x).either (t (Energy.flip m x))).sub
    rintro z ⟨y,p,q⟩
    exact (branch_cases p).imp (fun w => ⟨y,w,q⟩) (fun w => ⟨y,w,q⟩)
  have h := D.ind (r:=L₀) (a (Num.norm (V.root M))) e r n 0 (by rw [comm,p0]) (blank M)
  rw [p0] at h
  exact h.sub fun _ ⟨x,t⟩ => ⟨x,fun i y => (lt0 i y).elim,t⟩

end Observation

end Directed
