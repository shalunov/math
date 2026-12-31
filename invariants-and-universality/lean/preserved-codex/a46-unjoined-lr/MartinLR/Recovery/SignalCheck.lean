import MartinLR.Recovery.VerifiedAccess
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
variable {X Y Z : N M → Real M} {b₀ c₀ d₀ e₀ t₀ p₀ q₀ o₀ : Fn M}
variable {o : Real M}

theorem trial_access (x : Accessible o₀ X) (g : N M) (n : Computes o₀ f)
    (q : Computes o₀ q₀) (v : Computes o₀ b₀) :
    Check o₀ (fun i => FirstJump.Internal.Shifted.Trial (X i) g (f i)
      (q₀ i) (sample (b₀ i))) :=
  ((access_verified x q.left).both
    (Finite.rowPC q.left (kon g) (n.pair q.right.left)
      ((kon 1).pair q.right.right))).both (inCylPC v q.right.right)

theorem signalPC (o : Real M) (e g : N M) (n : Computes (bit o) f)
    (m : Computes (bit o) d₀) (r : Accessible (bit o) X) (s : Accessible (bit o) Y)
    (v : Computes (bit o) b₀) :
    Check (bit o) (fun i => Signal o e g (f i) (d₀ i) (X i) (Y i) (sample (b₀ i))) := by
  let T := fun i q w =>
    q ≤ d₀ i ∧ w ≤ d₀ i ∧ lo (hi (hi q)) ≤ d₀ i ∧
    ProofBits (join o (X i)) e (sample w) (lo (lo q)) (d₀ i) ∧
    FirstJump.Internal.Shifted.Trial (join (sample w) (Y i)) g (f i) q (sample (b₀ i))
  have p : Check (bit o) (fun i => T (lo (lo i)) (hi (lo i)) (hi i)) := by
    have q : Computes (bit o) (fun i => hi (lo i)) := ident.left.right
    have y := m.ap ident.left.left
    exact (Check.le q y).both ((Check.le ident.right y).both
      ((Check.le q.right.right.left y).both
        ((proofBitsPC ((accessSelf o).weave (r.pre ident.left.left)) e (sampleAccess ident.right)
          q.left.left y).both (trial_access ((sampleAccess ident.right).weave
            (s.pre ident.left.left)) g (n.ap ident.left.left) q (v.ap ident.left.left)))))
  have u := access_bound (F:=fun i w => T (lo i) (hi i) w) p (m.ap ident.left)
  apply (access_bound (F:=fun i q => ∃ w, w ≤ d₀ i ∧ T i q w) u m).congr
  exact fun _ => ⟨fun ⟨q,_,w,_,t⟩ => ⟨q,w,t⟩,fun ⟨q,w,t⟩ => ⟨q,t.1,w,t.2.1,t⟩⟩

end Triangle
end MartinLR.Recovery
