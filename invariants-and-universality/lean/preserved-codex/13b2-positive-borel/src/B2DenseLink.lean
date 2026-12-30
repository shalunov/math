import B2DenseMinimum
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

theorem testFamily.dense_fall [Countable V.obj] (u : testFamily M p Y b H)
    (h : realizesPrefixes M b H y) (l : strictLink V γ (sectionLevels V T x y) w v)
    (d : V.mem r₁ H) (e : V.mem r₂ H)
    (c : denseHeight M γ T (oldLabel M x) b r₁ w α)
    (k : denseHeight M γ T (oldLabel M x) b r₂ v β) : V.mem β α := by
  obtain ⟨i,j,left,right,ij,sub⟩ := l
  obtain ⟨q,a,qa,pin⟩ := u.pins _ right.1
  obtain ⟨_,pair,l₁,l₂⟩ := u.directed _ _ d e
  obtain ⟨_,_,pq,qr⟩ := u.directed _ _ pair qa
  obtain ⟨_,a₁,c₁⟩ := c.read (pq.trans l₁)
  obtain ⟨_,a₂,c₂⟩ := k.read (a₁.trans (pq.trans l₂))
  obtain ⟨_,g,t⟩ := generate O a₂.1
  let e' := checkInclusion M g
  have yj := h.window g qa right.1 pin (g.weaker _ t _ (a₂.trans (a₁.trans qr)))
  have jw := (rank_nat e').mpr right.1
  have rel := (e'.mem _ _).mpr ij
  have yi := InternalTree.shrink yj ((ord_mem (extension M g).omega_ord jw).1 _ rel)
  have a' := (settles.truth M g).mpr ⟨_,t,c₁.down a₂⟩
  have b' := (settles.truth M g).mpr ⟨_,t,c₂⟩
  rw [oldLabel.value] at a' b'
  exact (e'.mem _ _).mp (a'.drop (linkedAt.level.mpr
    ⟨_,_,left.window e' yi,right.window e' yj,rel,old_subset e' sub⟩) b')

theorem testFamily.unsettled [Countable V.obj] (u : testFamily M p Y b H)
    (h : realizesPrefixes M b H y) (fm : V.Map f V.omega γ)
    (path : ∀ i, V.mem i V.omega →
      ∃ w, wordAt V γ (sectionLevels V T x y) i w ∧ V.sub w f) :
    ∃ i w, wordAt V γ (sectionLevels V T x y) i w ∧ V.sub w f ∧
      ∀ q, V.mem q H → ∀ α, ¬denseHeight M γ T (oldLabel M x) b q w α := by
  by_contra n
  have row i (iw : V.mem i V.omega) :
      ∃ w q α, wordAt V γ (sectionLevels V T x y) i w ∧ V.sub w f ∧ V.mem q H ∧
        denseHeight M γ T (oldLabel M x) b q w α := by
    obtain ⟨w,r,z⟩ := path i iw
    by_contra a
    exact n ⟨i,w,r,z,fun q v α b' => a ⟨w,q,α,r,z,v,b'⟩⟩
  obtain ⟨w,q,α,r,t,j,d⟩ := row _ V.laws.infinity.1.1
  have s' : denseSample M γ T (oldLabel M x) b H f α := ⟨_,_,_,r.1,r.2.2,t,j,d⟩
  obtain ⟨_,⟨i,v,_,iw,l,e,k,c⟩,sm⟩ := s'.lowest u
  have hv := wordAt.prefix fm path iw l e
  obtain ⟨w',q',β,v',z,p',d'⟩ := row _ (V.laws.infinity.1.2 _ iw)
  have ij := (V.mem_succ i i).mpr (.inr rfl)
  have link : strictLink V γ (sectionLevels V T x y) v w' :=
    ⟨_,_,hv,v',ij,words_on_branch fm hv e v' z ij⟩
  exact sm _ (u.dense_fall h link k p' c d') ⟨_,_,_,v'.1,v'.2.2,z,p',d'⟩


end IU13B2.Dyadic.InternalTree.Loom
