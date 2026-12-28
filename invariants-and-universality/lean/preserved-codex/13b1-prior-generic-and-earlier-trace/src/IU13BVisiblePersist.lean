import IU13BVisibleRecover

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
open IU13B1.RankClock
variable {P₀ ρ₀ ρ₁ ρ₂ G : M.obj}


def Posted (M : ZFCModel.{0}) (F d π κ b ρ x : M.obj) :=
  ∃ f, Falling M F d x κ f ∧ Diagram M d π ρ F f ∧ ∀ i, M.mem i F →
    ∃ n, M.mem n M.omega ∧ ∀ j, M.mem j M.omega → M.mem n j →
      Shown M b j (M.app f i)

theorem rise_iff (o : M.Ordinal κ) (sub : M.sub X κ) (rl : Rising M l κ X)
    (hi : M.mem i κ) (hj : M.mem j κ) :
    M.mem (M.app l i) (M.app l j) ↔ M.mem i j := by
  have a := rl.1.2 _ hi
  have b := rl.1.2 _ hj
  refine ⟨?_,rl.2 _ _ _ _ a.2 b.2⟩
  intro h
  rcases o.2.2 i j hi hj with rfl|k|k
  · exact (not_self M _ h).elim
  · exact k
  exact (not_self M _ (o.2.1 _ (sub _ a.1) _ (rl.2 _ _ _ _ b.2 a.2 k) _ h)).elim

theorem post (o : M.Ordinal κ) (sub : M.sub X κ) (rl : Rising M l κ X)
    (mg : M.Map g M.omega κ) (mw : M.Map w M.omega X) (jw : Change M l g w) (st : Stores M b w)
    (list : Lists M F f g) (f₀ : Falling M F d x κ f) (e₀ : Diagram M d π ρ F f) :
    Posted M F d π κ b ρ x := by
  obtain ⟨a,m,e⟩ := Towers.compose f₀.1 rl.1
  have eq (i j) (hi : M.mem i F) (hj : M.mem j F) :
      M.mem (M.app a i) (M.app a j) ↔ M.mem (M.app f i) (M.app f j) := by
    rw [e.equal f₀.1 rl.1 m hi,e.equal f₀.1 rl.1 m hj]
    exact rise_iff o sub rl (f₀.1.2 _ hi).1 (f₀.1.2 _ hj).1
  refine ⟨a,⟨widen m sub,fun i j hi hj pi' pj c =>
    (eq _ _ hj hi).mpr (f₀.2 _ _ hi hj pi' pj c)⟩,
    fun i j hi hj => (eq i j hi hj).trans (e₀ i j hi hj),?_⟩
  intro i hi
  obtain ⟨n,hn,h⟩ := list i hi
  refine ⟨n,hn,?_⟩
  intro j hj hnj
  have ea : M.app w n = M.app a i := by
    rw [jw.equal mg rl.1 mw hn,e.equal f₀.1 rl.1 m hi,h]
  exact (displays st hj _).mpr ⟨n,hnj,ea ▸ (mw.2 n hn).2⟩

end IU13B1.VisibleOrder
