import B2UnequalWords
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

def splitTuple (M : Presentation O) (γ T a b p χ ξ : V.obj) :=
  ∃ q n m F f z t w v α, IU11121.Forcing.Refines O q p ∧
    V.mem n V.omega ∧ V.mem m V.omega ∧ V.Product V.omega m F ∧ V.Map f n F ∧
    risingTuple V m χ z ∧ risingTuple V m χ t ∧ V.Map w n ξ ∧ V.Map v n ξ ∧
    spelled V f z w ∧ spelled V f t v ∧ settles M γ T a b q v α ∧ rankSplit M γ T a b q w

theorem testFamily.split_tuple [Countable V.obj] (u : testFamily M p Y b H)
    (o : V.Ordinal κ) (s₁ : V.sub χ κ) (s₂ : V.sub ξ γ)
    (c : V.Product V.omega χ ξ) (d : V.Product V.omega X Z) (s : V.sub X χ)
    (a₀ : ∀ m, V.mem m V.omega → ∃ t, risingTuple V m X t)
    (blank : blankSection M γ T a b p)
    (k : ∀ n v D, V.mem n V.omega → V.Map v n Z → rankColor M γ T a b v D →
      denseColor M p D → V.mem D Y)
    (h : ∃ n w, V.mem n V.omega ∧ V.Map w n ξ ∧
      ∀ q, V.mem q H → ∀ α, ¬denseHeight M γ T a b q w α) :
    splitTuple M γ T a b p χ ξ := by
  obtain ⟨n,w,nw,mw,g₀⟩ := h
  obtain ⟨m,z,F,f,t,m₁,g,f₀,r⟩ := rankSpelling o s₁ c nw mw
  obtain ⟨t₀,r₁,h₁⟩ := a₀ _ t
  obtain ⟨v,vm,p₀⟩ := spelled.make f₀ g r₁ d
  obtain ⟨K,w₁⟩ := rankColor.make M γ T a b v
  have sub : V.sub Z ξ := by
    intro x i
    obtain ⟨_,_,h₂,h₃,rfl⟩ := (d _).mp i
    exact (product_entry c _ _).mpr ⟨h₂,s _ h₃⟩
  have v₀ : V.Map v n ξ := ⟨vm.1,fun i l => ⟨sub _ (vm.2 i l).1,(vm.2 i l).2⟩⟩
  have widen {a'} (m' : V.Map a' n ξ) : V.Map a' n γ :=
    ⟨m'.1,fun i l => ⟨s₂ _ (m'.2 i l).1,(m'.2 i l).2⟩⟩
  obtain ⟨q,j,b₀⟩ := u.meets _ (k _ _ _ nw vm w₁ (fun _ u₀ => w₁.dense nw (widen v₀) blank u₀))
  obtain ⟨_,α,e'⟩ := (w₁ q).mp b₀
  obtain ⟨r',i',q',p'⟩ := u.directed _ _ j u.start
  exact ⟨r',n,m,F,f,z,t₀,w,v,α,p',nw,t,g,f₀,m₁,
    ⟨⟨r₁.1,fun i l => ⟨s _ (r₁.2 i l).1,(r₁.2 i l).2⟩⟩,h₁⟩,mw,v₀,r,p₀,
    e'.down q',blank.split_rank nw (widen mw) p' (g₀ _ i')⟩


end IU13B2.Dyadic.InternalTree.Loom
