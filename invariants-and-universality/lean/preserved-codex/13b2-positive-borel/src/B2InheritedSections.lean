import B2RankOnDemand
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

def chainImages (ι : Inclusion V N₀) (η : Inclusion N₀ W₁) : Inclusion V W₁ where
  j x := η.j (ι.j x)
  inj _ _ e := ι.inj _ _ (η.inj _ _ e)
  members a t := by
    constructor
    · intro p
      obtain ⟨_,q,rfl⟩ := (η.members _ _).mp p
      obtain ⟨x,r,rfl⟩ := (ι.members _ _).mp q
      exact ⟨x,r,rfl⟩
    rintro ⟨x,r,rfl⟩
    exact (η.mem _ _).mpr ((ι.mem _ _).mpr r)

theorem real_image (ι : Inclusion V N₀) (h : real V x) : real N₀ (ι.j x) := by
  apply (N₀.laws.power_spec _ _).mpr
  rw [← ι.natural]
  exact (rank_subset ι).mpr ((V.laws.power_spec _ _).mp h)

def markedSection (V : ZFCModel.{0}) (π d K : V.obj) :=
  Grid V π ∧ ∃ F Y Q, words V F ∧ V.Map d F V.omega ∧ V.InjOn d F ∧
    recordedStems V F d Y Q K

def rankSystem (V : ZFCModel.{0}) (π F d J K : V.obj) :=
  Grid V π ∧ words V F ∧ V.Map d F V.omega ∧ V.InjOn d F ∧ sectionArrows V F d J ∧
  ∀ a X, observes V K a X → valid V F d X

theorem markedSection.system (h : markedSection V π d K) (ι : Inclusion V N₀) :
    ∃ F J, rankSystem N₀ (ι.j π) (ι.j F) (ι.j d) (ι.j J) (ι.j K) ∧
      ∀ {W₁ : ZFCModel.{0}} (η : Inclusion N₀ W₁),
        rankSystem W₁ (η.j (ι.j π)) (η.j (ι.j F)) (η.j (ι.j d)) (η.j (ι.j J)) (η.j (ι.j K)) := by
  obtain ⟨s,F,Y,Q,w,m,l,c⟩ := h
  obtain ⟨J,e⟩ := sectionArrows.make V F d
  have lift {Y₀ : ZFCModel.{0}} (q : Inclusion V Y₀) :
      rankSystem Y₀ (q.j π) (q.j F) (q.j d) (q.j J) (q.j K) := by
    have v := lift_map q m
    rw [q.natural] at v
    exact ⟨rank_grid q s,rank_words q w,v,lift_inj q m l,e.image q,
      fun _ _ o => c.valid_new q w m l o⟩
  exact ⟨F,J,lift ι,fun {_} η => lift (chainImages ι η)⟩

end IU13B2.Dyadic.InternalTree.Loom
