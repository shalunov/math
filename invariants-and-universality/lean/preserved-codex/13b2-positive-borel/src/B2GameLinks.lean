import B2GameStep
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
variable {C₁ O₁ R₁ F₁ E₂ A₁ M₁ V₁ Y₂ : V.obj}
variable {L₀ L₁ D₀ D₁ E₀ W₀ R₀ J₂ L₂ D₂ : V.obj}

structure roundLinks (V : ZFCModel.{0}) (Z L₀ L₁ D₀ E₀ E₁ W₀ W₁ U U₁ Ω : V.obj) : Prop where
  left : V.Map L₀ V.omega U
  right : V.Map L₁ V.omega U
  parents : V.Map D₀ V.omega V.omega
  enter : V.Map E₀ V.omega U₁
  back : V.Map E₁ V.omega U₁
  lower : V.Map W₀ V.omega Ω
  upper : V.Map W₁ V.omega Ω
  rise : ∀ i, V.mem i V.omega → V.mem (V.app W₀ i) (V.app W₁ i) ∧
    V.mem (V.app W₁ i) (V.app W₀ (V.succ i))
  outward : ∀ i, V.mem i V.omega → doubledEntry V Z L₀ L₁ D₀ E₀ W₀ W₁ i
  inward : ∀ i, V.mem i V.omega → doubledReturn V L₀ L₁ E₁ W₀ W₁ i

theorem roundLinks.paired (p : roundLinks V Z L₀ L₁ D₀ E₀ E₁ W₀ W₁ U U₁ Ω)
    (c : doubleClock V Z) :
    ∃ L D E W, stageLinks V L D E W U U₁ ∧ woven V Z L L₀ L₁ ∧
      woven V Z D D₀ Z ∧ woven V Z E E₀ E₁ ∧ woven V Z W W₀ W₁ := by
  obtain ⟨L,l,h⟩ := c.weave p.left p.right
  obtain ⟨D,d,t⟩ := c.weave p.parents c.map
  obtain ⟨E,e,g⟩ := c.weave p.enter p.back
  obtain ⟨W,w,q⟩ := c.weave p.lower p.upper
  change woven V Z L L₀ L₁ at h
  change woven V Z W W₀ W₁ at q
  have m : earlierPlace V Z D₀ := by
    intro i iw
    rcases p.outward _ iw with ⟨a,_⟩|⟨j,b,r,_⟩
    · exact .inl a
    exact .inr ⟨j,b,r⟩
  refine ⟨L,D,E,W,⟨l,d,e,⟨_,w⟩,q.rise c p.rise,m.before c t,?_⟩,h,t,g,q⟩
  intro k y
  change cutStep V (V.app L (V.app D k)) (V.app L k) (V.app L (V.succ k))
    (V.app E k) (V.app W k) (fun η => V.mem (V.app D k) k → V.mem η (V.app W (V.app D k)))
  obtain ⟨i,b,rfl|rfl⟩ := c.cover _ y
  · rw [(t _ b).1,(h _ b).1,(h _ b).2,(g _ b).1,(q _ b).1]
    rcases p.outward _ b with ⟨r,u⟩|⟨j,s,r,u⟩
    · rw [r,h.start c,q.start c]
      exact u
    have jw := V.omega_ord.1 _ b _ s
    rw [r,(h _ jw).2,(q _ jw).2]
    exact u.mapGuard (fun _ a _ => a)
  rw [(t _ b).2,(h _ b).1,(h _ b).2,h.next c b,(g _ b).2,(q _ b).2,(q _ b).1]
  exact cutStep.mapGuard (p.inward i b) (fun _ a _ => a)

end IU13B2.Dyadic.InternalTree.Loom
