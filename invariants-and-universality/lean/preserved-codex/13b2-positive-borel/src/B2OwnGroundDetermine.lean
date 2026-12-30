import B2OwnGroundElementary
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


/-- For the original signed payoff, the opposing table hypothesis would
generate an issued arena on one of the two actual projected trees. -/
theorem projectionWitness.determined [Countable V.obj]
    (p : projectionWitness (levyPresentation V δ) R ξ P Q)
    (s : signedPayoff V R) (w : Woodin V δ) (r : V.mem V.omegaTwo δ)
    (t : allLiteralTails V) : won V R := by
  by_contra z
  have h := s.no_table z
  obtain ⟨a⟩ := actualAlphabet.make w
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  obtain ⟨c,y⟩ := entrySymbol.make G
  obtain ⟨d,e,_⟩ := a.fresh_systems w
  obtain ⟨_,_,_,_,_,ax⟩ := p.1
  obtain ⟨_,_,_,m,n⟩ := ax.ground.codec
  have board : boardCase G a d c ξ P Q := by
    refine ⟨w,r,t,y,e,ax.ground.ordinal,ax.heightAbove a w.1.1.1,
      ?_,(p.2 a.gen).2,p.forced_side h.failure a⟩
    intro x q
    exact ⟨m.levels x (ax.ground.levels q).1 (ax.ground.levels q).2,
      n.levels x (ax.ground.levels q).2 (ax.ground.levels q).1⟩
  obtain ⟨b⟩ := board.arena
  exact b.excluded

theorem allSignedProjections.wins [Countable V.obj] (u : allSignedProjections V)
    (w : Woodin V δ) (r : V.mem V.omegaTwo δ) (t : allLiteralTails V) :
    ∀ R, originalSign V R → won V R := by
  intro R s
  obtain ⟨_,_,_,p⟩ := u R s _ (levyPresentation V δ)
  exact p.determined s.signed.1 w r t

end IU13B2.Dyadic.InternalTree.Loom
