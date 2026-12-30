import B2AncestryUniqueRoute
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

def cutSuccessor (V : ZFCModel.{0}) (L j k m ℓ : V.obj) (R : V.obj → Prop) :=
  ∃ μ η J₁ K Z P F E W q C B N U σ X,
    subtreeCarrier V (V.app L k) (V.app L (V.succ m)) j μ ℓ J₁ K Z P F E W q ∧
    returnCut V C μ ℓ j J₁ K F E W q B N U σ ∧
    seedBridge V C B N J₁ K Z P F E ∧
    V.mem C (V.app L k) ∧ V.mem η (V.app L k) ∧ stageLevel V (V.app L k) η C ∧
    V.Ordinal η ∧ widthGuard V (V.app L k) V.omega η ∧ V.mem μ η ∧ R η ∧
    V.mem B (V.app L m) ∧ V.mem N (V.app L m) ∧ V.mem ℓ (V.app L m) ∧ V.mem J₁ (V.app L m) ∧
    V.Ordinal ℓ ∧ widthGuard V (V.app L m) V.omega ℓ ∧
    V.mem X (V.app L m) ∧ stageLevel V (V.app L m) ℓ X ∧
    V.mem X (V.app L (V.succ m)) ∧ stageLevel V (V.app L (V.succ m)) ℓ X

structure stageLinks (V : ZFCModel.{0}) (L D E W U U₁ : V.obj) : Prop where
  levels : V.Map L V.omega U
  parents : V.Map D V.omega V.omega
  edges : V.Map E V.omega U₁
  widths : ∃ Ω, V.Map W V.omega Ω
  rise : ∀ n, V.mem n V.omega → V.mem (V.app W n) (V.app W (V.succ n))
  prior : ∀ n, V.mem n V.omega → V.mem (V.app D n) (V.succ n)
  step : ∀ n, V.mem n V.omega → cutSuccessor V L (V.app E n) (V.app D n) n (V.app W n)
    (fun η => V.mem (V.app D n) n → V.mem η (V.app W (V.app D n)))

theorem stageLinks.series (u : stageLinks V L D E W U U₁) :
    linkSeries V L D E U U₁ := by
  refine ⟨u.levels,u.parents,u.edges,?_,u.prior,?_⟩
  · intro i w
    rcases omega_split w with rfl|⟨n,t,rfl⟩
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,s,_⟩ := u.step _ w
      have y := s.trans
      rcases (V.mem_succ _ _).mp (u.prior _ w) with h|h
      · exact (V.laws.empty_spec _ h).elim
      rwa [h] at y
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,s,_⟩ := u.step _ t
    exact s.target
  intro i w
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,s,_⟩ := u.step _ w
  exact s.arrow

theorem stageLinks.nodes (u : stageLinks V L D E W U U₁)
    (h : immediateArrow V D E I J) : nodeIssuers V L I J W := by
  refine ⟨u.widths,u.rise,?_⟩
  intro k m j _ a s g
  obtain ⟨rfl,rfl⟩ := (h _ _ _ a).mp ⟨s,g⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,y,f₀,b,t,r,l,o,q,s₀,i,m₁,m₂,m₃,m₄,
    o₁,h₀,p₁,p₂,p₃,p₄⟩ := u.step _ a
  exact ⟨_,_,_,_,_,_,_,_,f₀.node y b t r l o q s₀ m₁ m₂ m₃ m₄ o₁ h₀ p₁ p₂ p₃ p₄,i⟩

end IU13B2.Dyadic.InternalTree.Loom
