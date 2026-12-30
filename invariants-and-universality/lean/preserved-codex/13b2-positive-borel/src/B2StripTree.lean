import B2StripLetters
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

theorem stripLetters.widen (k : stripLetters V β ξ U L)
    (l : stripLetters V κ γ A D) (s₁ : V.sub β κ) (z : V.mem w ξ) :
    V.mem w γ ∧ (V.mem w U ↔ V.mem w A) ∧ ∀ a, V.atPair L w a → V.atPair D w a := by
  obtain ⟨n,a,h,j,rfl⟩ := (k.product _).mp z
  have t := s₁ _ j
  refine ⟨(product_entry l.product _ _).mpr ⟨h,t⟩,(k.test h j).trans (l.test h t).symm,?_⟩
  intro a' q
  rw [← map_at k.value q,map_at k.value (k.digit _ _ h j)]
  exact l.digit _ _ h t

theorem stripLetters.transfer (k : stripLetters V β ξ U L)
    (l : stripLetters V κ γ A D) (s₁ : V.sub β κ)
    (o : rankTree V π ξ β K J U L Q) (r : rankTree V π γ κ K J A D T)
    (p : V.mem z Q) : V.mem z T := by
  obtain ⟨n,x,y,w,rfl,e⟩ := (o z).mp p
  obtain ⟨wn,a,b,m,t,f,d,h,c,i,j,u⟩ := e
  apply r.entry.mpr
  refine ⟨wn,a,b,⟨m.1,fun i v =>
    ⟨(k.widen l s₁ (m.2 i v).1).1,(m.2 i v).2⟩⟩,t,f,d,
    ⟨h.1,fun i v => ⟨s₁ _ (h.2 i v).1,(h.2 i v).2⟩⟩,?_,i,j,u⟩
  intro a' v e₀ q p'
  obtain ⟨s₂,r₂⟩ := c _ _ _ q p'
  obtain ⟨_,x',y'⟩ := k.widen l s₁ (pair_domain m q).2
  exact ⟨s₂.trans x',y' _ r₂⟩

def stripEscape (M : Presentation O) (γ ξ T x b Y : V.obj) :=
  ∃ n w D, V.mem n V.omega ∧ V.Map w n ξ ∧
    rankColor M γ T (oldLabel M x) b w D ∧ ¬V.mem D Y

theorem stripLetters.escape (k : stripLetters V β ξ U L)
    (l : stripLetters V κ γ A D) (s₁ : V.sub β κ)
    (r : rankTree V π γ κ K J A D T) (h : Grid V π) (v : rankReads V π K J β x y)
    (e : ∀ f, V.Map f V.omega γ →
      (∀ n, V.mem n V.omega → ∃ w, V.Map w n γ ∧ V.sub w f ∧ sectionEntry V T x y n w) →
      escapesList M γ T x b Y f) : stripEscape M γ ξ T x b Y := by
  obtain ⟨Q,o⟩ := rankTree.make V π ξ β K J U L
  obtain ⟨f,m,t⟩ := v.path h k.bank o
  have widen {n g} (a : V.Map g n ξ) : V.Map g n γ :=
    ⟨a.1,fun i u => ⟨(k.widen l s₁ (a.2 i u).1).1,(a.2 i u).2⟩⟩
  obtain ⟨n,w,D',u,j,z,q,d⟩ := e f (widen m) (fun n i => by
    obtain ⟨w,a,c,p₁,p₂,v₁,v₂,v₃,g₁,g₂,rfl,rfl,rfl,b₁⟩ := t _ i
    exact ⟨w,widen a,c,p₁,p₂,_,_,_,g₁,g₂,rfl,rfl,rfl,k.transfer l s₁ o r b₁⟩)
  exact ⟨n,w,D',u,⟨j.1,fun i a => ⟨(pair_domain m (show V.atPair f i (V.app w i)
    from z _ (j.2 i a).2)).2,(j.2 i a).2⟩⟩,q,d⟩

end IU13B2.Dyadic.InternalTree.Loom
