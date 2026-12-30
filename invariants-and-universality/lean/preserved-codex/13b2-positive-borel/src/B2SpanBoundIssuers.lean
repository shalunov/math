import B2SpanBoundPath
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


variable {ω₁ J₁ U₁ E₁ y₁ b₁ o₁ : V.obj}
variable {C O₁ R₁ F₁ E₂ A₁ M₁ V₁ Y₂ : V.obj}


structure internalLinks (V : ZFCModel.{0}) (L D E W U U₁ : V.obj) : Prop where
  series : linkSeries V L D E U U₁
  widths : ∃ Ω, V.Map W V.omega Ω
  rise : ∀ n, V.mem n V.omega → V.mem (V.app W n) (V.app W (V.succ n))
  step : ∀ n, V.mem n V.omega →
    relativeStep V (V.app L (V.app D n)) (V.app L n) (V.app L (V.succ n))
      (V.app E n) (V.app W n) (fun η => V.mem (V.app D n) n → V.mem η (V.app W (V.app D n)))

theorem internalLinks.nodes (u : internalLinks V L D E W U U₁)
    (h : immediateArrow V D E I J) : nodeIssuers V L I J W := by
  refine ⟨u.widths,u.rise,?_⟩
  intro k m j _ a s g
  obtain ⟨rfl,rfl⟩ := (h _ _ _ a).mp ⟨s,g⟩
  obtain ⟨μ,η,I₁,K,Z,P,F,E₁,_,_,C,B,N,_,_,A,y,f₀,kc,co,t,r,l,o,q,s₀,i,m₁,m₂,m₃,m₄,
    o₁,h₀,p₁,p₂,p₃,p₄⟩ := u.step _ a
  have b := l.ordinalSub o y.trans r _ s₀
  have c := (f₀.arrow.1.2 _ b).1
  have w : V.mem (V.app W m) B := by
    rcases ord_trichotomy_native o₁ (f₀.arrow.map_ordinal f₀.target b (ord_mem o s₀)) with eq|p|p
    · rwa [eq]
    · exact f₀.target _ c _ p
    exact (IU16410.not_self V _ (f₀.jump _ p)).elim
  have z : issuedRestriction V C B N μ (V.app W m) I₁ K := by
    refine ⟨f₀.source,f₀.target,f₀.arrow.1,y.owns.labels,?_,b,kc,co,f₀.jump,w,f₀.span⟩
    intro a x _ v
    obtain ⟨_,_,h⟩ := (y.owns.tuples a).mp x
    obtain ⟨_,_,e⟩ := h.1 _ v
    exact ⟨_,_,e⟩
  refine ⟨_,_,_,_,_,_,_,_,⟨z,⟨t,r⟩,⟨m₁,m₂,m₃,m₄⟩,⟨o,q,l,s₀⟩,f₀.image.symm,?_,
    y.span,⟨o₁,h₀⟩,⟨p₁,p₂⟩,p₃,p₄⟩,i⟩
  intro x b
  rw [← f₀.restriction _ b]
  exact (f₀.arrow.1.2 _ b).2

end IU13B2.Dyadic.InternalTree.Loom
