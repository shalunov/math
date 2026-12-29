import RR.ModelRecoveryAt
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4400000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}


open Listing Listing.Lottery Listing.Lottery.Shift Listing.Lottery.Shift.Energy

open Reading

/-- The two enumeration indices and the actual joint-law field are fixed
before the start tape. The same positive set works for both reductions. -/
theorem shared_recovery (ad : AD M) {g : Real M → Real M} {E : Real M}
    (w : Field (fun x => (g x).v)) (s : Small E)
    (inv : ∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
      degree (g x) = degree (g y)) :
    ∃ (J : Bi M) (T : Op M), BiD J ∧
      (∀ i, bit (parameter J) i = 1 ↔ High J (lo i) (sample (hi i)) (lo (hi i))) ∧
      ¬Thin (fun x => ¬AllOpen E x ∧ Listing.run T (visible g x) = parameter J ∧
        Listing.run (decode M) (join (parameter J) (Listing.graph x)) = visible g x)
        (eighth M) := by
  let b := ninth M
  let d := primaryWidth b
  let e := auxiliaryWidth b d
  exact recovery_at (e:=e) (d:=d) (b:=b) ad w s (refl _) (refl _) (refl _) inv

theorem recovery : Recovery.{u} := by
  intro M ad _ g E w s inv
  obtain ⟨J,T,_,_,l⟩ := shared_recovery ad w s inv
  refine ⟨parameter J,eighth M,fun h => l (h.sub ?_)⟩
  exact fun _ t => ⟨t.1,⟨T,t.2.1⟩,decode M,t.2.2⟩

end RR.Internal
