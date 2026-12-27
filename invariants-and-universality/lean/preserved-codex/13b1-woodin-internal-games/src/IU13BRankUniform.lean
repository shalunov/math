import IU13BRankNorm

/-! The actual internal rank function is onto omega-one. Its
restrictions to analytic and Borel sets of well-founded trees have
countable ordinal bounds, with one fixed function for all restrictions. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
namespace Height
variable {G O Q r l p z : M.obj}

theorem Norm.bounds (h : Norm M d W f) (sub : M.sub A W)
    (b : ∃ β, M.mem β M.omegaOne ∧ ∀ x s α, M.mem x A → M.mem α M.omegaOne →
      exactHeight M M.omega d x s α → M.mem α β) :
    ∃ γ, M.mem γ M.omegaOne ∧ M.AtMost γ M.omega ∧ ∀ x, M.mem x A → M.mem (M.app f x) γ := by
  obtain ⟨β,hβ,k⟩ := b
  obtain ⟨γ,hγ,r,v⟩ : ∃ γ, M.mem γ M.omegaOne ∧ M.sub β γ ∧ M.mem M.empty γ := by
    have o := M.laws.omegaOne_spec.2.1
    have e := M.laws.infinity.1.1
    rcases (first M).1.1.2.2 _ _ hβ o with u|u|u
    · exact ⟨M.omega,o,fun _ y => u ▸ y,e⟩
    · exact ⟨M.omega,o,M.omega_ord.1 _ u,e⟩
    · exact ⟨β,hβ,fun _ y => y,(first M).1.1.2.1 _ hβ _ u _ e⟩
  refine ⟨γ,hγ,below_one hγ,?_⟩
  intro x hx
  rcases h.2 _ (sub _ hx) with d|d
  · exact r _ (k _ _ _ hx (h.1.2 _ (sub _ hx)).1 d)
  · rw [d.2]
    exact v

theorem rank_boundedness (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) :
    ∃ f E H, Norm M d W f ∧ M.Onto f W M.omegaOne ∧
      family M d E H ∧ M.Map H M.omegaOne W ∧ M.InjOn H M.omegaOne ∧
      (∀ α, M.mem α M.omegaOne → M.app f (M.app H α) = α) ∧
      ∀ A, M.sub A W → (analyticSet M A ∨
        ∃ t b, (∀ U, M.mem U t ↔ CantorOpen M U) ∧ Generated M (M.power M.omega) t b ∧ M.mem A b) →
        ∃ β, M.mem β M.omegaOne ∧ M.AtMost β M.omega ∧ ∀ x, M.mem x A → M.mem (M.app f x) β := by
  obtain ⟨f,k⟩ := norm_exists w m inj wf
  obtain ⟨E,H,c⟩ := codes m
  have r (α) (a : M.mem α M.omegaOne) := k.calibration w m inj wf c a
  refine ⟨f,E,H,k,fun _ a => ⟨_,c.member m inj wf a,r _ a⟩,c,
    ⟨c.reals.1,fun _ a => ⟨c.member m inj wf a,(c.reals.2 _ a).2⟩⟩,
    rank_injective w m inj c,r,?_⟩
  rintro A sub (h|⟨t,b,p,q,h⟩)
  · exact k.bounds sub (analytic_ceiling w m inj wf h sub)
  · exact k.bounds sub (borel_ceiling w m inj wf p q h sub)

end Height
end IU13B.ModelBT.Wadge.Rank
