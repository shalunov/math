import RR.ModelStable
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Path
open Reading
variable {T U : N M → Real M → Real M} {w : N M} {G : Real M → Prop}
variable {H : Real M → Real M} {L : Engine M} {p : Op M}

def Correct (G : Real M → Prop) (H : Real M → Real M)
    (T : N M → Real M → Real M) (w n : N M) (p : Op M) :=
  ∀ x, G x → G (act T w n x) → applyAt p (encode w n) (H x) = H (act T w n x)

theorem correctD (d : FamilyD M T) (g : Region M G) (h : MapD H)
    (w : N M) (p : Op M) : LocalPred M (fun i => Correct G H T w i p) := by
  intro Γ A j t
  apply D.allR
  let v := RV.view (V.last A)
  have a := actD d (Num.const w) t.up v
  exact (g v).imp ((g a).imp (eqD (applyD p (encodeD (Num.const w) t.up) (h v)) (h a)))

/-- Internal induction over arbitrary finite words. There is no requirement
that any proper partial product carry the original input into G. -/
theorem correct (d : FamilyD M T) (e : FamilyD M U) (g : Region M G) (h : MapD H)
    (a : Aligned T U m L.count) (b : Sparse G T U m L.count k)
    (r : Reliable L.count k L.need) (f : Edges G H T U m L) (q : L.Solves p)
    (l : labels w n m) : Correct G H T w n p := by
  apply D.ind (r:=fun j => j ≤ n → Correct G H T w j p) _ _ _ n (refl _)
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const _)).imp (correctD d g h w p j)
  · intro _ x _ _
    rw [encode0,q.1,act0 d]
  intro j ih t x u z
  rw [actS d] at z
  rw [actS d,encodeS]
  exact step_correct d e g a b r f q (fun i y => l i (trans y (Sle.mp t)))
    (l j (Sle.mp t)) u z (ih (le_of_lt (Sle.mp t)))

/-- One fixed list for all words and all pairs of good endpoints. -/
theorem uniform (d : FamilyD M T) (e : FamilyD M U) (g : Region M G) (h : MapD H)
    (a : Aligned T U m L.count) (b : Sparse G T U m L.count k)
    (r : Reliable L.count k L.need) (f : Edges G H T U m L) :
    ∃ p, ∀ w n, labels w n m → Correct G H T w n p := by
  obtain ⟨p,q⟩ := L.bank
  exact ⟨p,fun _ _ => correct d e g h a b r f q⟩

end Path

end Listing
end RR.Internal
