import B2GameReplay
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

structure roundTurns (V : ZFCModel.{0}) (Z D₀ E₀ E₁ R₀ P T J₁ z f A₁ B d : V.obj) : Prop where
  saved : ∃ Ω, V.Map A₁ V.omega Ω
  words : ∃ Ω, V.Map B V.omega Ω
  lengths : V.Map d V.omega V.omega
  start : V.app A₁ V.empty = z
  step : ∀ i, V.mem i V.omega →
    policyRound V (V.app (V.app R₀ (V.succ i)) P) (V.app (V.app R₀ (V.succ i)) T)
      (V.app (V.app R₀ (V.succ i)) J₁) (V.app (V.app R₀ (V.succ i)) f)
      (V.app (V.app E₁ i) (V.app A₁ i)) (V.app A₁ (V.succ i))
  extend : ∀ i j, V.mem i V.omega → V.mem j i → V.app D₀ i = V.succ (V.app Z j) →
    V.mem (V.app d j) (V.app d i) ∧ V.sub (V.app (V.app E₀ i) (V.app B j)) (V.app B i)

theorem roundTurns.combine (p : roundTurns V Z D₀ E₀ E₁ R₀ P T J₁ z f A₁ B d)
    (h : earlierPlace V Z D₀) (c : placeClock V Z X) (t : woven V Z D D₀ Z)
    (g : woven V Z E E₀ E₁) (r : woven V Z R R₀ R₁) :
    ∃ A' B' d', localTurns V D E R P T J₁ z f X A' B' d' ∧
      ∀ i, V.mem i V.omega → V.app B' (V.succ (V.app Z i)) = V.app B i ∧
        V.app d' (V.succ (V.app Z i)) = V.app d i := by
  obtain ⟨_,m⟩ := p.saved
  obtain ⟨_,w⟩ := p.words
  obtain ⟨A',y,a⟩ := c.weave m m
  obtain ⟨B',b,b'⟩ := c.marked w
  obtain ⟨d',l,v⟩ := c.weave p.lengths p.lengths
  change woven V Z A' A₁ A₁ at a
  have o : ¬V.mem V.empty X := by
    have e := c.even _ V.laws.infinity.1.1
    rwa [c.start] at e
  refine ⟨A',B',d',⟨⟨_,y⟩,⟨_,b⟩,l,(a.start c.todoubleClock).trans p.start,o,?_,?_⟩,
    fun _ i => ⟨b' _ i,(v _ i).2⟩⟩
  · intro k j u
    obtain ⟨i,s,rfl|rfl⟩ := c.cover _ j
    · exact (u (c.odd _ s)).elim
    rw [(t _ s).2,r.next c.todoubleClock s,(g _ s).2,(a _ s).1,a.next c.todoubleClock s]
    exact ⟨c.even _ s,(p.step _ s).finite⟩
  intro k j u
  obtain ⟨i,s,rfl|rfl⟩ := c.cover _ j
  · rw [(t _ s).1] at u ⊢
    rcases h _ s with e|⟨j',q,e⟩
    · exact (o (e ▸ u)).elim
    have w' := V.omega_ord.1 _ s _ q
    rw [e,(v _ w').2,(v _ s).2,(g _ s).1,b' _ w',b' _ s]
    exact p.extend _ _ s q e
  rw [(t _ s).2] at u
  exact (c.even _ s u).elim

end IU13B2.Dyadic.InternalTree.Loom
