import B2OwnPlayChallenge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}


/-- The sign obstruction at the actual Woodin, with both forced projections
    and the ground and lifted levels on precisely those two trees. -/
structure boardCase (G : SharpEMDecoder V) (a : actualAlphabet V δ) (d c ξ P Q : V.obj) : Prop where
  woodin : Woodin V δ
  room : V.mem V.omegaTwo δ
  literal : allLiteralTails V
  symbol : entrySymbol G c
  read : lengthRead V δ (V.app a.H δ) d
  height : V.Ordinal ξ
  above : V.mem δ ξ
  base : ∀ x y, levelTree V ξ (sectionLevels V P x y) ∧ levelTree V ξ (sectionLevels V Q x y)
  image : ∀ x y, levelTree a.ext (a.emb.j ξ) (sectionLevels a.ext (a.emb.j P) x y) ∧
    levelTree a.ext (a.emb.j ξ) (sectionLevels a.ext (a.emb.j Q) x y)
  opposed : sideBlocked a.emb ξ P Q

theorem fixedRootOutcome.board (u : fixedRootOutcome V) :
    pairedResult V ∨ ∃ δ, ∃ a : actualAlphabet V δ, ∃ G : SharpEMDecoder V, ∃ d c ξ P Q,
      boardCase G a d c ξ P Q := by
  obtain ⟨δ,w,r,_,_,_,t,_,_,⟨a⟩,_,q⟩ := u
  rcases q with l|⟨R,ξ,P,Q,_,h,p,G,c,y,s⟩
  · exact .inl l
  obtain ⟨d,e,_⟩ := s a
  obtain ⟨_,_,_,_,_,ax⟩ := p.1
  obtain ⟨_,_,_,m,n⟩ := ax.ground.codec
  refine .inr ⟨δ,a,G,d,c,ξ,P,Q,w,r,t,y,e,ax.ground.ordinal,ax.heightAbove a w.1.1.1,
    ?_,(p.2 a.gen).2,p.forced_side h.failure a⟩
  intro x z
  exact ⟨m.levels x (ax.ground.levels z).1 (ax.ground.levels z).2,
    n.levels x (ax.ground.levels z).2 (ax.ground.levels z).1⟩

end IU13B2.Dyadic.InternalTree.Loom
