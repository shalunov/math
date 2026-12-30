import B2SilverInputs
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

structure decisionCodes (M : Presentation O) (π J I K L b W B i q f α β u v : V.obj) : Prop where
  early : V.mem α i ∧ V.mem β i ∧ V.mem V.omega i
  left : V.mem u α
  right : V.mem v α
  codes : ∃ X R F T g, Marked V α X R β F B T g (decisionRoot M π J I K L b W) ∧
    V.app g u = q ∧ V.app g v = f

theorem silverContext.codes (h : silverContext M π J I K L b W B i κ χ j U O₀ C₀ E₀ S₀ 𝒥₀)
    (s₁ : O.valid q) (w₁ : V.mem n V.omega) (w₂ : V.mem m V.omega)
    (c : V.Product V.omega m F) (d : V.Map f n F) :
    ∃ α β u v, decisionCodes M π J I K L b W B i q f α β u v := by
  obtain ⟨α,X,R,β,a,T,g,r,t,y,z⟩ := h.coded
  have p : markedPacket M α X R β a B T g (V.ordered π (V.ordered J I))
      (V.ordered K L) (V.ordered b (V.power W)) := z
  obtain ⟨r₁,_,_,_,r₂⟩ := p.fields
  obtain ⟨u,u₀,u₁⟩ := z.total _ (z.trans _ r₁ _ ((M.valid _).mpr s₁))
  obtain ⟨Z,l,e⟩ := h.pattern
  have fw : V.mem f (V.power W) := by
    apply (V.laws.power_spec _ _).mpr
    intro k s₂
    obtain ⟨k',j',rfl⟩ := d.1 _ s₂
    refine (product_entry e _ _).mpr ⟨V.omega_ord.1 _ w₁ _ j',?_⟩
    obtain ⟨_,_,j₁,j₂,j₃⟩ := (c _).mp (d.2 _ j').1
    rw [j₃]
    exact (product_entry l _ _).mpr ⟨j₁,V.omega_ord.1 _ w₂ _ j₂⟩
  obtain ⟨v,v₀,v₁⟩ := z.total _ (z.trans _ (decisionPair z.trans r₂).2 _ fw)
  exact ⟨α,β,u,v,⟨r,t,y⟩,u₀,v₀,X,R,a,T,g,z,u₁,v₁⟩

def sameType (V : ZFCModel.{0}) (U C₀ S₀ B i m κ z t₀ : V.obj) :=
  ∀ a b, V.Map a V.omega U → V.Map b V.omega U →
    (∀ k, V.mem k V.omega →
      (V.app a k = V.app b k ∧ (V.app a k = B ∨ V.mem (V.app a k) i ∨ V.app a k = κ)) ∨
      ∃ r, V.mem r m ∧ V.app z r = V.app a k ∧ V.app t₀ r = V.app b k) →
    ∀ c, V.mem c C₀ → (V.atPair S₀ c a ↔ V.atPair S₀ c b)

theorem silverFrame.fullType (h : silverFrame V B 𝒥₀ i κ χ j U O₀ C₀ E₀ S₀)
    (o : V.mem m V.omega) (l : risingTuple V m χ z) (u : risingTuple V m χ t₀) :
    sameType V U C₀ S₀ B i m κ z t₀ := by
  obtain ⟨v,d,e⟩ := h.extend o l
  obtain ⟨w,f₀,g₀⟩ := h.extend o u
  have it := (sharp_actual_em_tail_sound h.tail).ord _ h.top
  intro a b ma mb x
  apply h.tuple i ⟨h.strip.anchor,it.1 _ h.high _ h.strip.above⟩ _
    (V.laws.infinity.1.2 _ o) _ _ e g₀ _ _ ma mb
  intro k q
  rcases x k q with ⟨eq,r|r|r⟩|⟨r,t,j₁,j₂⟩
  · exact .inl ⟨eq,.inl r⟩
  · exact .inl ⟨eq,.inr r⟩
  · exact .inr ⟨m,(V.mem_succ _ _).mpr (.inr rfl),d.1.trans r.symm,
      f₀.1.trans (r.symm.trans eq)⟩
  exact .inr ⟨r,(V.mem_succ _ _).mpr (.inl t),(d.2 _ t).trans j₁,
    (f₀.2 _ t).trans j₂⟩

end IU13B2.Dyadic.InternalTree.Loom
