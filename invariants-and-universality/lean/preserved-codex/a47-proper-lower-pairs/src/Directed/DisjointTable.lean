import Directed.ObservationApprox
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


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
variable {E H₀ : N M → Real M → Prop} {v L r : N M}
variable {n₁ n₂ n₃ n₄ : Γ → N M}

def approx (D E : Real M → Prop) (b : N M) :=
  Thin (fun x => ¬ (D x ↔ E x)) b

theorem approx.symm {E : Real M → Prop} (h : approx D E b₀) : approx E D b₀ :=
  Thin.sub h (fun _ v t => v t.symm)

theorem approx.next {E F : Real M → Prop} (h : approx D E (S b₀)) (g : approx E F (S b₀)) :
    approx D F b₀ :=
  Thin.sub (Thin.either h g) (by
    intro _ v
    apply or_iff_not_imp_left.mpr
    intro t q
    exact v ((not_not.mp t).trans q))

def codeFor (E : N M → Real M → Prop) (r : N M) (x : Real M) :=
  ∀ i, E i x ↔ r = S i

theorem codeForD (g : ChoiceDef M E) (r : Num A p) (a : RV A x) :
    IU823FO.D A (fun w => codeFor E (p w) (x w)) := by
  apply IU823FO.D.allN
  let i := Num.norm (V.last A)
  exact (g i a.up).iff (r.up.eq i.s)

theorem table_code (ad : AD M) (g : ChoiceDef M E) (v : Disjoint E) (b : N M) :
    ∃ U m T, Thin (OpenAt U 0) b ∧
      ∀ x, ¬ OpenAt U 0 x → codeFor E (program m T 0 x) x := by
  let L := fun _ : N M => codeFor E
  have d : Requests M L := fun _ r x => codeForD g r x
  have s (x) : ∃ r, codeFor E r x := by
    by_cases t : ∃ i, E i x
    · obtain ⟨i,u⟩ := t
      refine ⟨S i,fun j => ⟨fun y => congrArg S (v i j x u y),fun z => ?_⟩⟩
      have p := congrArg pred z
      rw [pred_s,pred_s] at p
      exact p ▸ u
    exact ⟨0,fun i => ⟨fun w => (t ⟨i,w⟩).elim,fun w => (lt0 i (by rw [w];exact next i)).elim⟩⟩
  obtain ⟨U,m,T,p,h⟩ := finite_table ad d b (S 0) (fun _ _ => s)
  exact ⟨U,m,T,p,fun x t => h x t 0 (next _)⟩

end Predictor

end Directed
