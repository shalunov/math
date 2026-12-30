import B2CofinalSelection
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.lowPair (l : subtreeQuotient V A B f I K E F L q)
    (i : fiberIndex V I K f a D) (m : V.Map g₀ D A) (low : V.mem g₀ A) :
    V.atPair L g₀ a := by
  have d := (c₀.base.unary.2 _ ((V.laws.power_spec _ _).mpr i.sub)).2
  obtain ⟨_,e,w⟩ := c₀.base.first _ _ d
  rw [← map_at c₀.base.arrow.1 e] at w
  exact (l.classes.2 _ low _ i.label).mpr ⟨_,_,d,(w _ i.label).mpr i.hit,i.sub,m⟩

include c₀ in
theorem fiberModel.names (l : subtreeQuotient V A B f I K E F L q)
    (ix : V.sub A X) (span : NominalSpan V A B f I) (m : V.mem y B) :
    ∃ g a, V.atPair L g a ∧ V.atPair (V.app f g) a y := by
  have z := c₀.base
  rcases span _ m with ⟨x,h,rfl⟩|⟨g,a,s',i,_,e,u⟩
  · obtain ⟨g,v,t⟩ := IU1796.History.constant_graph K h
    have low : V.mem g A := by
      rw [c₀.first] at v ⊢
      exact returnClosed.rank c₀.low c₀.col (c₀.first ▸ z.small) (V.pair K g)
        _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) (fun _ w => w)
        _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)) v
    have r : relativeTicket V (fun _ s => ∀ i, V.mem i (s 0) → V.atPair (s 1) i (s 2)) := by
      apply relativeTicket.inside
      apply relativeTicket.atPair
    refine ⟨_,_,c₀.lowPair l c₀.emptyIndex v low,?_⟩
    exact ((innerEmbedding.ofFull z.arrow z.source z.target).read r
      (push K (push g (V.env x))) (by rintro (_|_|_); exact z.small; exact low; exact h)).mp
        (fun i u => (t i u) ▸ (v.2 i u).2) _ c₀.emptyIndex.hit
  obtain ⟨D,g',k,low,n,sub⟩ := c₀.selection i s' ⟨_,e⟩
  obtain ⟨x,e'⟩ := c₀.literal k (g₀:=g') (by
    exact ⟨n.1,fun _ t => ⟨ix _ (n.2 _ t).1,(n.2 _ t).2⟩⟩) low
  exact ⟨_,_,c₀.lowPair l k n low,u _ (sub _ e') ▸ e'⟩


end IU13B2.Dyadic.InternalTree.Loom
