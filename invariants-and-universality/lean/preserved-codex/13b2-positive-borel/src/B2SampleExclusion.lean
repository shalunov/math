import B2SampleTransfer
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

def sampledPath (M : Presentation O) (γ T a b Y x y : V.obj) :=
  ∃ f, V.Map f V.omega γ ∧ ∀ i, V.mem i V.omega →
    ∃ w D, wordAt V γ (sectionLevels V T x y) i w ∧ V.sub w f ∧
      V.mem D Y ∧ rankColor M γ T a b w D

theorem testFamily.excludes [Countable V.obj] (u : testFamily M p Y b H)
    (h : realizesPrefixes M b H y) : ¬sampledPath M γ T (oldLabel M x) b Y x y := by
  rintro ⟨f,fm,t⟩
  have ht (i) (m : V.mem i V.omega) :
      ∃ w, wordAt V γ (sectionLevels V T x y) i w ∧ V.sub w f := by
    obtain ⟨w,_,a₀,z,_⟩ := t _ m
    exact ⟨w,a₀,z⟩
  obtain ⟨w,D,a₀,z,d,c⟩ := t _ V.laws.infinity.1.1
  obtain ⟨q,q₀,q₁⟩ := u.meets _ d
  obtain ⟨_,α,e⟩ := (c _).mp q₁
  have a₁ : sampledHeight M γ T (oldLabel M x) b H f α :=
    ⟨q,_,w,q₀,a₀.1,a₀.2.2,z,e⟩
  obtain ⟨β,⟨r,i,v,l,k,m,s₁,s₂⟩,small⟩ := a₁.minimum u
  have hv := wordAt.prefix fm ht k m s₁
  obtain ⟨w',D',z',s',d',c'⟩ := t _ (V.laws.infinity.1.2 _ k)
  obtain ⟨r',l',q'⟩ := u.meets _ d'
  obtain ⟨_,ξ,e'⟩ := (c' _).mp q'
  have ij := (V.mem_succ i i).mpr (.inr rfl)
  have vw : strictLink V γ (sectionLevels V T x y) v w' :=
    ⟨i,_,hv,z',ij,words_on_branch fm hv s₁ z' s' ij⟩
  exact small _ (u.fall h vw l l' s₂ e') ⟨r',_,_,l',z'.1,z'.2.2,s',e'⟩

theorem coneList.omits [Countable V.obj] (l : coneList M p Y) (v : O.valid p)
    (c : Count V Y) (b : V.obj) :
    ∃ y, real V y ∧ ∀ γ T x, ¬sampledPath M γ T (oldLabel M x) b Y x y := by
  obtain ⟨_,w⟩ := l.walk v c b
  obtain ⟨_,h⟩ := w.family
  obtain ⟨y,t⟩ := h.sample
  exact ⟨y,t.1,fun _ _ _ => h.excludes t⟩

end IU13B2.Dyadic.InternalTree.Loom
