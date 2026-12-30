import B2RankRespell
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

def variesDecision (M : Presentation O) (γ T a b w v q : V.obj) :=
  ¬((∃ α, settles M γ T a b q w α) ↔ ∃ α, settles M γ T a b q v α)

def tupleDisagreement (M : Presentation O) (γ T a b χ ξ : V.obj) :=
  ∃ q n m F f z t w v, O.valid q ∧ V.mem n V.omega ∧ V.mem m V.omega ∧
    V.Product V.omega m F ∧ V.Map f n F ∧ risingTuple V m χ z ∧ risingTuple V m χ t ∧
    V.Map w n ξ ∧ V.Map v n ξ ∧ spelled V f z w ∧ spelled V f t v ∧
    variesDecision M γ T a b w v q

theorem rankColor.different (d : rankColor M γ T a b w D) (k : rankColor M γ T a b v K)
    (h : D ≠ K) : ∃ q, O.valid q ∧ variesDecision M γ T a b w v q := by
  by_contra x₀
  apply h
  apply V.laws.ext
  intro q
  rw [d,k]
  exact and_congr_right (fun z => Classical.byContradiction fun n => x₀ ⟨q,z,n⟩)

theorem stripEscape.disagree (o : V.Ordinal κ) (s₁ : V.sub χ κ)
    (c : V.Product V.omega χ ξ) (d : V.Product V.omega X Z) (u : V.sub X χ)
    (a₀ : ∀ m, V.mem m V.omega → ∃ t, risingTuple V m X t)
    (h : stripEscape M γ ξ T x b Y)
    (k : ∀ n v D, V.mem n V.omega → V.Map v n Z →
      rankColor M γ T (oldLabel M x) b v D → V.mem D Y) :
    tupleDisagreement M γ T (oldLabel M x) b χ ξ := by
  obtain ⟨n,w,D,y,l,e,j⟩ := h
  obtain ⟨m,z,F,f,t,m₁,g,f₀,r⟩ := rankSpelling o s₁ c y l
  obtain ⟨t₀,r₁,h₁⟩ := a₀ _ t
  obtain ⟨v,vm,p₀⟩ := spelled.make f₀ g r₁ d
  obtain ⟨K,w₁⟩ := rankColor.make M γ T (oldLabel M x) b v
  obtain ⟨q,v₀,q₀⟩ := e.different w₁ (fun r₀ => j (r₀.symm ▸ k _ _ _ y vm w₁))
  have sub : V.sub Z ξ := by
    intro a i
    obtain ⟨_,_,h₂,h₃,rfl⟩ := (d _).mp i
    exact (product_entry c _ _).mpr ⟨h₂,u _ h₃⟩
  exact ⟨q,n,m,F,f,z,t₀,w,v,v₀,y,t,g,f₀,m₁,
    ⟨⟨r₁.1,fun i a => ⟨u _ (r₁.2 i a).1,(r₁.2 i a).2⟩⟩,h₁⟩,l,
    ⟨vm.1,fun i a => ⟨sub _ (vm.2 i a).1,(vm.2 i a).2⟩⟩,r,p₀,q₀⟩

end IU13B2.Dyadic.InternalTree.Loom
