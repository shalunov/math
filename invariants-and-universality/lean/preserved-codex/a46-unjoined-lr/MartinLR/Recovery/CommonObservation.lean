import MartinLR.Recovery.SoftNear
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

variable {p b d : N M}

def Conflict (E : Real M) (β C : Real M → Real M)
    (i n w k m L d p b : N M) (x r s : Real M) :=
  TruePrice E β C (strong (data C i)) x r s i n w k m L ∧
  Thin (Trial r k (Triangle.table m L) (fun y =>
    ¬SmallMeans (data C i) d (S n) p s y)) b

theorem common_obstruction (ad : AD M)
    (p₀ : ProjectionData Φ o Y₀ E i g β C τ μ) (pieces : Pieces C i U)
    (t : Strip l z) (v : MartinLof x z)
    (a : Obstruction E β C i U l j e w x f z h r s) (p b : N M) :
    ∃ d, Later fun n => ∃ k m L, Correct z k (Triangle.table m L) ∧
      High f e (lo (lo i)) n w (hi i) k m L ∧
      TruePrice E β C (strong (data C i)) x z h i n w k m L ∧
      ∀ q, ∃ x' r' s', Agree x x' q ∧ Agree r r' q ∧ Agree s s' q ∧
        Strip l r' ∧ Kept U j s' ∧ Conflict E β C i n w k m L d p b x' r' s' := by
  obtain ⟨l₀,w₀⟩ := exists_separated a.2.1 t (.inr v) a.1
  obtain ⟨d,y,u⟩ := soft_neighborhood ad p₀ pieces a.2.2.1 w₀ p b
  obtain ⟨_,c,g⟩ := a.2.2.2 b
  refine ⟨d,plus y c,fun n e => ?_⟩
  obtain ⟨_,k,m,L,t₁,t₂,t₃,t₄⟩ := g n (ll (leQ ..) e)
  obtain ⟨J,j₀⟩ := u (S n) (ll (ll (leP ..) e) (le_of_lt (next _)))
  refine ⟨k,m,L,t₁,t₂,t₃,fun q => ?_⟩
  obtain ⟨x',r',s',v₁,v₂,v₃,v₄,v₅,v₆⟩ := t₄ (plus J q)
  exact ⟨x',r',s',v₁.mono (leQ ..),v₂.mono (leQ ..),v₃.mono (leQ ..),v₄,v₅,v₆,
    j₀ r' s' v₅ (v₂.mono (leP ..)) (v₃.mono (leP ..)) _ _ (correct_matches t₁)⟩

end MartinLR.Recovery.Hidden
