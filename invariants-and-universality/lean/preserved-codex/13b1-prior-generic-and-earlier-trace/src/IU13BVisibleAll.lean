import IU13BVisiblePriority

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

theorem least_any (w : words M F) (md : M.Map d F M.omega) (vx : valid M F d x)
    (fall : Falling M F d x κ f) (sub : M.sub B F) (hit : M.mem t B) :
    ∃ v, M.mem v B ∧ ∀ u, M.mem u B → ¬Earlier M M.omega d x u v := by
  classical
  by_cases a : ∀ u, M.mem u B → present M d x u
  · obtain ⟨v,h,j⟩ := least_present w md vx fall sub hit a
    exact ⟨v,h,fun u k p => p.elim (fun l => j _ k l.2.2) (fun l => l.1 (a u k))⟩
  push Not at a
  obtain ⟨u,k,p⟩ := a
  obtain ⟨C,o⟩ := M.cut M.omega (push B (push d (M.env x)))
    (fun y => ∃ v, M.mem v (y 1) ∧ M.atPair (y 2) v (y 0) ∧ ¬present M (y 2) (y 3) v)
    (by unfold present; int16410)
  change ∀ i, M.mem i C ↔ M.mem i M.omega ∧ ∃ v, M.mem v B ∧ M.atPair d v i ∧ ¬present M d x v at o
  have into (v) (hv : M.mem v B) (z : ¬present M d x v) :=
    (o _).mpr ⟨(md.2 _ (sub _ hv)).1,v,hv,(md.2 _ (sub _ hv)).2,z⟩
  obtain ⟨i,j,h⟩ := M.laws.foundation _ (nonempty_set (into _ k p))
  obtain ⟨_,v,hv,y,z⟩ := (o _).mp j
  obtain rfl := map_at md y
  refine ⟨v,hv,?_⟩
  intro s g r
  rcases (priority md (sub _ g) (sub _ hv)).mp r with l|l
  · exact z l.2.1
  exact h _ (l.2.resolve_left z) (into _ g l.1)

def Code (M : ZFCModel.{0}) (F d x R : M.obj) :=
  ∀ u v, M.mem u F → M.mem v F →
    (M.atPair R (M.app d u) (M.app d v) ↔ Earlier M M.omega d x u v)

theorem code (md : M.Map d F M.omega) (inj : M.InjOn d F) (x : M.obj) : ∃ R, Code M F d x R := by
  obtain ⟨R,r⟩ := M.relate M.omega M.omega (push d (push x (M.env M.omega)))
    (fun y => ∃ u v, M.atPair (y 2) u (y 0) ∧ M.atPair (y 2) v (y 1) ∧
      Earlier M (y 4) (y 2) (y 3) u v) (by unfold Earlier present Before; int16410)
  change M.Rel M.omega M.omega R (fun i j => ∃ u v, M.atPair d u i ∧ M.atPair d v j ∧
      Earlier M M.omega d x u v) at r
  refine ⟨R,?_⟩
  intro u v hu hv
  rw [r.2 _ _ (md.2 _ hu).1 (md.2 _ hv).1]
  refine ⟨?_,fun p => ⟨_,_,(md.2 _ hu).2,(md.2 _ hv).2,p⟩⟩
  rintro ⟨s,t,l,m,p⟩
  obtain rfl := inj _ _ (pair_domain md l).1 hu (map_at md l)
  obtain rfl := inj _ _ (pair_domain md m).1 hv (map_at md m)
  exact p

end IU13B1.VisibleOrder
