import MartinLR.Recovery.Excess
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open FirstJump Signed Triangle
open FirstJump.Coding.Internal (Clock vd Later)
variable {E : Real M} {C β τ μ g : Real M → Real M} {f h : Real M} {l e : N M}
variable {Φ : Real M → M.obj} {Y₀ : Real M → Prop} {o : AddressOrder M}

theorem excess_obstruction (ad : AD M)
    (data₀ : ProjectionData Φ o Y₀ E i g β C τ μ) (pieces : Pieces C i U)
    (t : Strip l z) (v : MartinLof x z)
    (a : Obstruction E β C i U l j e w x f z h r s) (p b : N M) :
    ∃ d, (∀ s, Kept U j s → ∀ u, d ≤ u → Controlled (data C i) u s) ∧
      Later fun n => ∃ k m L, Correct z k (Triangle.table m L) ∧
        High f e (lo (lo i)) n w (hi i) k m L ∧
        TruePrice E β C (strong (data C i)) x z h i n w k m L ∧
        Nearby E β C i U l j w x r s n k m L ∧
        Thin (Trial r k (Triangle.table m L) (Excess (data C i) d s (S n) p)) b := by
  obtain ⟨D,q⟩ := matched_excess ad data₀.grid.internal a.2.1 t v a.1
  let d := plus (startDepth p (plus D b)) (S (S (S j)))
  have u : ∀ s, Kept U j s → ∀ m, d ≤ m → Controlled (data C i) m s :=
    fun y e m r => ((pieces.2 j).2 y e).2 m (ll (leQ ..) r)
  have c := ((pieces.2 j).2 s a.2.2.1).1
  obtain ⟨w₀,h₀⟩ := q p b d (leP ..) s (fun d x r => (c d x r).1) (u s a.2.2.1)
  obtain ⟨_,m,h₁⟩ := a.2.2.2 b
  refine ⟨d,u,plus w₀ m,fun n z₀ => ?_⟩
  obtain ⟨_,k,y,L,c₀,c₁,c₂,c₃⟩ := h₁ n (ll (leQ ..) z₀)
  refine ⟨k,y,L,c₀,c₁,c₂,c₃,h₀ _ (ll (ll (leP ..) z₀) (le_of_lt (next n))) _ _ ?_⟩
  exact correct_matches c₀

end MartinLR.Recovery.Hidden
