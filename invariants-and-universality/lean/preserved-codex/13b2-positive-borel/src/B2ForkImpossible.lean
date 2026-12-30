import B2ReadBankPair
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

variable {C : V.obj} {𝓖 : SharpTruthFrame V U B}

variable {ℛ₀ : V.obj → V.obj → Prop} {l l' : Nat}

theorem forkRows.impossible
    (h : silverContext M π J I K L b W B i κ χ j U O₀ C₀ E₀ S₀ 𝒥₀)
    (d : stripLetters V κ γ A D) (c : V.Product V.omega χ ξ)
    (t : rankTree V π γ κ K J A D T ∨ rankTree V π γ κ L I A D T) :
    ¬forkRows M π J I K L b W B i κ χ U C₀ S₀ γ T ξ := by
  rintro ⟨r₁,r₂,n,m,F,f,z,t₀,w,v,a,d₂,nw,mw,p,q,g,g',u,u',s,s',et,
    _,_,_,⟨α,β,j₁,j₂,code⟩,_,_,_,φ,bad⟩
  have ground := sharp_actual_em_tail_sound h.frame.tail
  have oi := ground.ord _ h.frame.strip.anchor
  have o := ground.ord _ h.frame.strip.cap
  have base := code.constants κ z t₀ oi a d₂
  let R := graphSeed V B i κ z t₀
  have ow := code.early.2.2
  have init {x} (l : V.mem x i) : fixedAt V B R 0 x :=
    fixedAt.input (sharp_literal_constructible_all_ordinals V B (ord_mem oi l))
      (.inl ⟨rfl,.inr (.inl l)⟩)
  have k : fixedAt V B R 0 κ := fixedAt.input
    (sharp_literal_constructible_all_ordinals V B o) (.inl ⟨rfl,.inr (.inr rfl)⟩)
  have mo := init ow
  have me := init (oi.1 _ ow _ V.laws.infinity.1.1)
  have ml := init (oi.1 _ ow _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1))
  have gc := mo.product k d.product
  have tc : fixedAt V B R 11 T := by
    rcases t with t|t
    · exact t.fixed o base.prefixMap base.keys base.first mo me ml k d
    exact t.fixed o base.prefixMap base.other base.second mo me ml k d
  have l := g.widen h.frame.strip.strip.1
  have r := g'.widen h.frame.strip.strip.1
  have e := graphSeed.agree h.frame et ow mw l r
  have zz : movesAt V B R 0 z t₀ := ⟨h.frame.word mw l.1,h.frame.word mw r.1,
    show R z t₀ from .inr ⟨rfl,rfl⟩⟩
  have b₀ := s.pair p d.product q l.1 r.1 u u' s'
    ((init (oi.1 _ ow _ nw)).grow (by decide)) mo (init (oi.1 _ ow _ mw)) k base.pattern
    (zz.grow (by decide)) (marked_word B nw u c h.frame.strip.strip.1 o)
    (marked_word B nw u' c h.frame.strip.strip.1 o)
  exact bad (base.rows gc tc mo me b₀ e φ)


end IU13B2.Dyadic.InternalTree.Loom
