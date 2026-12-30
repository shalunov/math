import B2FixedTreeBody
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


theorem fixedAttemptBody.node :
    ActualAttemptNode V w z I E J π Q x ↔ ∃ n a, x = V.ordered n a ∧
      ∃ p g, a = V.ordered p g ∧ fixedAttemptBody V w z I E J π Q n p g := by
  constructor
  · rintro ⟨n,p,g,a,t,u,v,d,m,b,s,r,y,sh,h,k,l⟩
    refine ⟨n,a,t,p,g,u,v,d,m.map,b,fun _ _ e _ _ f i => s _ _ _ _ i e f,
      fun _ _ e => (r _).mp ⟨_,e⟩,?_,?_,sh,?_,?_,?_⟩
    · intro i σ q
      obtain ⟨j,j₁⟩ := (r i).mpr ⟨σ,q⟩
      exact ⟨j,(pair_domain m.map j₁).1,j₁⟩
    · rintro i σ v j τ d rfl
      exact y _ _ _ v d
    · intro i σ v
      obtain ⟨e,D,b,c,d⟩ := h _ _ v
      exact ⟨e,b,fixedAttemptRow.iff.mpr ⟨D,c,d⟩⟩
    · rintro i σ z₁ e₀
      subst i
      exact k _ z₁
    intro i σ p₀ j τ q m₀ o f r₀ u₁ x y₁ t₁ z₀ a₁ c eq₀ z₂ b₁ d₁ eq₂
    subst z₀ z₂
    exact l i j σ τ f x y₁ a₁ b₁ o p₀ q m₀ u₁ r₀ t₁ c d₁
  rintro ⟨n,a,t,p,g,u,v,d,m,b,s,r,r',y,sh,h,k,l⟩
  refine ⟨n,p,g,a,t,u,v,d,LevyGraph.of_map m,b,fun _ _ _ _ z x y => s _ _ x _ _ y z,
    ?_,fun _ _ _ x y₁ => y _ _ x _ _ y₁ rfl,sh,?_,fun _ a => k _ _ a rfl,?_⟩
  · intro i
    constructor
    · rintro ⟨j,w⟩
      exact r _ _ w
    rintro ⟨σ,x⟩
    obtain ⟨j,_,w⟩ := r' _ _ x
    exact ⟨j,w⟩
  · intro i σ q
    obtain ⟨e,v,t⟩ := h _ _ q
    obtain ⟨D,w,s⟩ := fixedAttemptRow.iff.mp t
    exact ⟨e,D,v,w,s⟩
  intro i j σ τ f x y a b o p q m u r t c d
  exact l _ _ p _ _ q m _ _ r u _ _ t _ _ c rfl _ _ d rfl

theorem fixedNodeTicket (V : ZFCModel.{0}) (w z I E J r Q x : Nat) :
    relativeTicket V (fun _ s => ActualAttemptNode V (s w) (s z) (s I) (s E)
      (s J) (s r) (s Q) (s x)) := by
  simp_rw [fixedAttemptBody.node]
  apply relativeTicket.unpair
  apply relativeTicket.unpair
  apply fixedAttemptBody.ticket


end IU13B2.Dyadic.InternalTree.Loom
