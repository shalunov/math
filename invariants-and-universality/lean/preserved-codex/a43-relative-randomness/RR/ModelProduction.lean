import RR.ModelJointReverse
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

namespace Lottery

open Reading
variable {U W r : Real M} {a' : Real M} {t l b : N M}
variable {B : Bi M} {G : Real M → Prop} {H : Real M → Real M}

def Production (D : Moves M) (c : Coins D.m) (g : Real M → Real M) (E : Real M)
    (b : N M) :=
  ∃ (U : Real M) (p q : Op M), Bound U b ∧
    (∀ x, ¬OpenAt U b x → ¬AllOpen E x) ∧
    ∀ G, Clean D G → (∀ x, G x → ¬OpenAt U b x) →
      WorksOn D g G p q ∧
      ∃ (B : Bi M) (R : Real M), BiD B ∧ B = update D c q B ∧
        (∀ x, G x → ∀ y, B x y = visible g x) ∧
        (∀ i m x, Trigger R i m x ↔ High B i x m) ∧
        Thin (fun x => G x ∧ ¬ Below (visible g x) (join R (graph x))) (S (S 1))

theorem production (ad : AD M) {g : Real M → Real M} {E : Real M}
    (d : Field (fun x => (g x).v)) (s : Small E)
    (v : ∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
      degree (g x) = degree (g y))
    (D : Moves M) (c : Coins D.m) (b : N M) : Production D c g E b := by
  obtain ⟨U,p,q,k,l,t⟩ := plan ad d s v D b
  refine ⟨U,p,q,k,l,fun G h u => ?_⟩
  have r := t G h u
  have f : BiD (result D c q G g) := resultD D c q h.1 d
  have e (x) (a : G x) := result_good D c q h.1 d a
  obtain ⟨R,j,w⟩ := joint_reverse ad h.1 (visible_map d) f e
  exact ⟨r,_,R,f,fixed D c q h.1 d r.2.2,e,j,
    w.sub fun x a => ⟨a.1,fun o => a.2 ⟨decode M,o⟩⟩⟩

/-- Both the recursion on the random tape and the conditional marks here
refer to one and the same internally coded field. -/
theorem selected_production (ad : AD M) {F : Real M → M.obj} (f : DegreeMap F)
    {a : Real M → Real M} {D : Real M} (d : Field (fun t => (a t).v))
    (s : Small D) (v : ∀ x y, ¬AllOpen D x → ¬AllOpen D y → degree x = degree y →
      degree (a x) = degree (a y)) :
    ∃ (g : Real M → Real M) (C E : Real M), Field (fun x => (g x).v) ∧
      (∀ t, Reads C t (g t)) ∧ Small E ∧ (∀ x, ¬AllOpen E x → ¬AllOpen D x) ∧
      (∀ x, ¬AllOpen E x → F (a x) = degree (g x)) ∧
      (∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
        degree (g x) = degree (g y)) ∧
      ∀ (S : Moves M) (c : Coins S.m) (b : N M), Production S c g E b := by
  obtain ⟨g,C,E,w,r,u,b,j,h⟩ := select_common ad f d s v
  exact ⟨g,C,E,w,r,u,b,j,h,production ad w u h⟩

end Lottery

end Listing
end RR.Internal
