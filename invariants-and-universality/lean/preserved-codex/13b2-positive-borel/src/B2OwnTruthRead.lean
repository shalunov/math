import B2OwnTruthSyntax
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


variable {S₀ : returnData V} {U' g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


include q₀ in
theorem ownedQuotient.syntaxIff
    (nw : V.mem n V.omega) (u : codes V n X U) (v : codes V n T U')
    (pair : pairedRelation V n X T U U' Y Y') :
    ownedSyntax V A n X T U S₀.I S₀.K S₀.f p Y Y' ↔ ownedHolds V A S₀ n X T U p Y Y' := by
  have o := q₀.bridge.core.graph
  constructor
  · intro h a D g t k l
    have h' := h a D g t k.label k.dom k.sub
      ⟨_,(o.2 _ k.dom).2,k.hit⟩ l.1 l.2.1 l.2.2.1
    refine (q₀.truthSyntax nw u v pair k l.1 l.2.1).symm.trans (h' ?_)
    intro i iw
    obtain ⟨r,rx,m,e⟩ := l.2.2.2 _ iw
    refine ⟨r,rx,m.1,?_,_,_,rfl,(q₀.map.2 _ (q₀.rep k rx m.1)).2,?_⟩
    · intro x a
      have b := l.2.1.2 _ a
      exact ⟨_,_,b.2,(((u _).mp b.1).2 _ iw).2,
        by rw [← m.2 _ a]; exact (m.1.2 _ a).2⟩
    change V.atPair t i (fiberValue V p r a)
    rw [e]
    exact (l.2.2.1.2 _ iw).2
  intro h a D g t m d q hc gx e l s'
  obtain ⟨z,b,c⟩ := hc
  have k : ownedIndex V A S₀ a D := ⟨⟨m,q,by rwa [map_at o b]⟩,d⟩
  refine (q₀.truthSyntax nw u v pair k gx e).trans (h _ _ _ _ k ⟨gx,e,l,?_⟩)
  intro i iw
  obtain ⟨r,rx,d,w,_,_,rfl,p',t'⟩ := s' _ iw
  refine ⟨r,rx,⟨d,?_⟩,(map_at q₀.map p').trans (map_at l t').symm⟩
  intro x a
  obtain ⟨y,z,c',d',e'⟩ := w _ a
  rw [map_at e c',map_at d e',map_at ((u _).mp (pair_domain e c').2) d']

end IU13B2.Dyadic.InternalTree.Loom
