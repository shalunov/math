import RR.ModelForwardMarks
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

namespace Assembly
variable {b d : N M} {g : Real M → Real M} {E : Real M} {J : Bi M}

theorem read_joint (ad : AD M) (w : Field (fun x => (g x).v))
    (hb : ninth M ≤ b) (hd : primaryWidth b ≤ d) (he : auxiliaryWidth b d ≤ e)
    (z : Bound E (S b)) (c : Coins (pow d)) (p r : Op M)
    (j : BiD J)
    (h : Simulation (moves (pow_pos d) (pow_pos e)) d c p r g
      (residue (pow d) (pow e) E (S b)) J) :
    ∃ T : Op M, Thin (fun x => residue (pow d) (pow e) E (S b) x ∧
      Listing.run T (visible g x) ≠ parameter J) (eighth M) := by
  obtain ⟨R,sol,_,_,_,_,t⟩ := h
  have a : Calibrates (west M) (eight (pow d)) R g J
      (residue (pow d) (pow e) E (S b)) := by
    intro k
    obtain ⟨U,v,f⟩ := tail_code ad hb hd he z k
    exact ⟨U,v,fun x y n l w i p q => distance_rate (t x y n w i p) (f _ q n l)⟩
  exact forward_marks ad j (power_width _ _ hb hd) sol a w (residueR _ _ _ _)

theorem shared_domain {G : Real M → Prop} {R : Real M} {T U : Op M}
    (a : Thin (fun x => ¬G x) (eighth M)) (h : ∀ x, G x → ¬AllOpen E x)
    (u : Thin (fun x => G x ∧ Listing.run T (visible g x) ≠ R) (eighth M))
    (v : Thin (fun x => G x ∧ Listing.run U (join R (Listing.graph x)) ≠ visible g x) (eighth M)) :
    ¬Thin (fun x => ¬AllOpen E x ∧ Listing.run T (visible g x) = R ∧
      Listing.run U (join R (Listing.graph x)) = visible g x) (eighth M) := by
  intro t
  apply not_thin_univ M
  apply ((a.either u).either (v.either t)).sub
  intro x _
  by_cases z : G x
  · by_cases y : Listing.run T (visible g x) = R
    · by_cases p : Listing.run U (join R (Listing.graph x)) = visible g x
      · exact .inr (.inr ⟨h x z,y,p⟩)
      exact .inr (.inl ⟨z,p⟩)
    exact .inl (.inr ⟨z,y⟩)
  exact .inl (.inl z)
end Assembly

end RR.Internal
