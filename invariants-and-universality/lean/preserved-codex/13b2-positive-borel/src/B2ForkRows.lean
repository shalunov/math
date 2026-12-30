import B2MarkedRankTree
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

def forkRows (M : Presentation O) (π J I K L b W B i κ χ U C₀ S₀ γ T ξ : V.obj) : Prop :=
  ∃ r s n m F f z t w v,
    O.valid r ∧ O.valid s ∧
    V.mem n V.omega ∧ V.mem m V.omega ∧ V.Product V.omega m F ∧ V.Map f n F ∧
    risingTuple V m χ z ∧ risingTuple V m χ t ∧ V.Map w n ξ ∧ V.Map v n ξ ∧
    spelled V f z w ∧ spelled V f t v ∧ sameType V U C₀ S₀ B i m κ z t ∧
    V.mem r U ∧ V.mem s U ∧ V.mem f U ∧
    (∃ α β u v, decisionCodes M π J I K L b W B i r f α β u v) ∧
    (∃ α β u v, decisionCodes M π J I K L b W B i s f α β u v) ∧
    (∀ k, sharpLiteralConstructible V B (rawRankRow M γ T b r s w k)) ∧
    (∀ k, sharpLiteralConstructible V B (rawRankRow M γ T b r s v k)) ∧
    ∃ φ, ¬(sharpSat V B (rawRankRow M γ T b r s w) φ ↔ sharpSat V B (rawRankRow M γ T b r s v) φ)

theorem markedFork.rows [Countable V.obj]
    (h : silverContext M π J I K L b W B i κ χ j U O₀ C₀ E₀ S₀ 𝒥₀)
    (d : stripLetters V κ γ A D) (c : V.Product V.omega χ ξ)
    (t : rankTree V π γ κ K J A D T ∨ rankTree V π γ κ L I A D T)
    (l : markedFork M π J I K L b p W B i κ χ U C₀ S₀ γ T ξ) :
    forkRows M π J I K L b W B i κ χ U C₀ S₀ γ T ξ := by
  obtain ⟨q,r,s,n,m,F,f,z,t',w,v,_,br,nw,mw,a,d₁,zu,tu,wm,vm,u',v',et,
    _,ru,su,fu,cr,cs,hd,_,ρ,hr⟩ := l
  obtain ⟨pc,lc,cp,cj,ci,ck,cl,cb,_⟩ := h.fields
  have o := (sharp_actual_em_tail_sound h.frame.tail).ord _ h.frame.strip.cap
  have e := h.frame.elementary.1
  have tc : sharpLiteralConstructible V B T := by
    rcases t with t|t
    · exact t.inside o (e _ cp) (e _ ck) (e _ cj) d
    exact t.inside o (e _ cp) (e _ cl) (e _ ci) d
  have j₀ (x : V.obj) := rawRankRow.inside (w := x) (e _ pc) (e _ lc) br.1.1 br.2.1.1 (d.inside B o).1 tc (e _ cb)
  have w₁ := j₀ w (marked_word B nw wm c h.frame.strip.strip.1 o)
  have v₁ := j₀ v (marked_word B nw vm c h.frame.strip.strip.1 o)
  refine ⟨r,s,n,m,F,f,z,t',w,v,br.1.1,br.2.1.1,nw,mw,a,d₁,zu,tu,wm,vm,u',v',et,
    ru,su,fu,cr,cs,w₁,v₁,?_⟩
  exact not_forall.mp (hd.not_same hr br.1 br.2.1 w₁ v₁)


end IU13B2.Dyadic.InternalTree.Loom
