import IU13BVisibleLabels

namespace IU13B1.VisibleOrder
open IU13B1.Views
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}

open IU13B1.Towers IU13B.ModelBT.Wadge.Safety
variable {B₀ V₀ J₀ μ₀ ξ η γ i₁ q₀ z₀ z₁ : M.obj}


variable {F₀ G₀ D₀ H₀ L₀ L N : M.obj}

open IU13B1.Clock IU13B2.Dyadic
variable {i₂ i₃ y₀ y₁ y₂ W₀ W₁ W₂ j₀ j₁ f₁ f₂ φ χ l τ ψ σ θ : M.obj}

open IU13B.ModelBT.Wadge.Projective.Candidate
variable {c m q' s' t' n' x' a' b' : M.obj}

def Cell (M : ZFCModel.{0}) (o d π x k : M.obj) :=
  ∃ s t i j, M.atPair d s i ∧ M.atPair d t j ∧ Earlier M o d x s t ∧ Address M π i j k

def Run (M : ZFCModel.{0}) (o d π x ρ : M.obj) :=
  ∀ k, M.mem k ρ ↔ M.mem k o ∧ Cell M o d π x k

theorem program (M : ZFCModel.{0}) (d π : M.obj) :
    ∃ g, M.Map g (M.power M.omega) (M.power M.omega) ∧
      ∀ x, real M x → Run M M.omega d π x (M.app g x) := by
  obtain ⟨g,p⟩ := M.relate (M.power M.omega) (M.power M.omega) (push M.omega (push d (M.env π)))
    (fun a => Run M (a 2) (a 3) (a 4) (a 0) (a 1))
    (by unfold Run Cell Earlier Before present Address; int16410)
  change M.Rel _ _ g (Run M M.omega d π) at p
  refine ⟨g,p.map ?_⟩
  intro x _
  obtain ⟨ρ,t⟩ := M.cut M.omega (push M.omega (push d (push π (M.env x))))
    (fun a => Cell M (a 1) (a 2) (a 3) (a 4) (a 0))
    (by unfold Cell Earlier Before present Address; int16410)
  change Run M M.omega d π x ρ at t
  exact ⟨ρ,(M.laws.power_spec _ _).mpr (fun _ h => ((t _).mp h).1),t,
    fun _ _ v => M.laws.ext _ _ fun i => (v i).trans (t i).symm⟩

theorem Run.bit (c : Run M M.omega d π x ρ) (grid : Grid M π)
    (md : M.Map d F M.omega) (inj : M.InjOn d F) (hu : M.mem u F) (hv : M.mem v F) :
    Bit M π ρ (M.app d u) (M.app d v) ↔ Earlier M M.omega d x u v := by
  obtain ⟨P,o,y,z⟩ := grid
  have ij := (o _).mpr ⟨_,_,(md.2 _ hu).1,(md.2 _ hv).1,rfl⟩
  constructor
  · rintro ⟨w,h₀,t⟩
    obtain ⟨_,l,r,_,_,dx,dy,p,e⟩ := (c _).mp h₀
    have g := address_iff.mp e
    obtain ⟨u₁,u₂⟩ := ordered_inj (M := M)
      (z _ _ ij (pair_domain y g).1 ((map_at y (address_iff.mp t)).trans (map_at y g).symm))
    obtain rfl := inj _ _ hu (pair_domain md dx).1 (u₁.trans (map_at md dx).symm)
    obtain rfl := inj _ _ hv (pair_domain md dy).1 (u₂.trans (map_at md dy).symm)
    exact p
  intro l
  have a := address_iff.mpr (y.2 _ ij).2
  exact ⟨_,(c _).mpr ⟨(y.2 _ ij).1,_,_,_,_,(md.2 _ hu).2,(md.2 _ hv).2,l,a⟩,a⟩

end IU13B1.VisibleOrder
