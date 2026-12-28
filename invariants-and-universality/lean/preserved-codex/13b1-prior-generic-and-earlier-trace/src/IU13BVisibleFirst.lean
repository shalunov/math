import IU13BVisibleOrder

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

theorem different (hn : M.mem n M.omega) (hm : M.mem m M.omega) (l : M.Map s n M.omega) (r : M.Map t m M.omega) (e : s ≠ t) :
    ∃ i, M.mem i M.omega ∧ Apart M s t i := by
  by_contra no
  apply e
  apply M.laws.ext
  intro z
  constructor
  · intro h
    obtain ⟨i,k,rfl⟩ := l.1 _ h
    exact Classical.byContradiction fun w => no ⟨_,M.omega_ord.1 _ hn _ k,.inl ⟨_,h,w⟩⟩
  intro h
  obtain ⟨i,k,rfl⟩ := r.1 _ h
  exact Classical.byContradiction fun w => no ⟨_,M.omega_ord.1 _ hm _ k,.inr ⟨_,h,w⟩⟩

theorem mismatch (l : M.Map s n M.omega) (r : M.Map t m M.omega)
    (hn : M.mem n M.omega) (hi : M.mem i M.omega) (u : M.atPair s i a)
    (v : ¬M.atPair t i a) (w : ∀ j, M.mem j i → ¬Apart M s t j) :
    Before M M.omega s t ∨ Before M M.omega t s := by
  have agree (j) (h : M.mem j i) : ∃ a, M.atPair s j a ∧ M.atPair t j a := by
    have k := (l.2 _ (M.omega_ord.2.1 _ hn _ (pair_domain l u).1 _ h)).2
    exact ⟨_,k,Classical.byContradiction fun e => w _ h (.inl ⟨_,k,e⟩)⟩
  by_cases h : ∃ b, M.atPair t i b
  · obtain ⟨b,k⟩ := h
    rcases M.omega_ord.2.2 _ _ (pair_domain l u).2 (pair_domain r k).2 with rfl|j|j
    · exact (v k).elim
    · exact .inl ⟨i,hi,agree,a,u,fun _ w => (pair_eq r k w) ▸ j⟩
    exact .inr ⟨i,hi,fun n m => (agree n m).imp fun _ e => e.symm,
      b,k,fun _ w => (pair_eq l u w) ▸ j⟩
  exact .inl ⟨i,hi,agree,a,u,fun _ k => (h ⟨_,k⟩).elim⟩

theorem trichotomy (l : M.Map s n M.omega) (r : M.Map t m M.omega)
    (hn : M.mem n M.omega) (hm : M.mem m M.omega) (e : s ≠ t) :
    Before M M.omega s t ∨ Before M M.omega t s := by
  obtain ⟨j,hj,k⟩ := different hn hm l r e
  obtain ⟨B,z⟩ := M.cut M.omega (push s (M.env t))
    (fun a => Apart M (a 1) (a 2) (a 0)) (by unfold Apart; int16410)
  change ∀ i, M.mem i B ↔ M.mem i M.omega ∧ Apart M s t i at z
  obtain ⟨i,y,d⟩ := M.laws.foundation _ (nonempty_set ((z _).mpr ⟨hj,k⟩))
  obtain ⟨hi,m⟩ := (z _).mp y
  have u (a) (v : M.mem a i) (f : Apart M s t a) := d a v ((z _).mpr ⟨M.omega_ord.1 _ hi _ v,f⟩)
  rcases m with ⟨a,h,v⟩|⟨b,h,v⟩
  · exact mismatch l r hn hi h v u
  exact (mismatch r l hm hi h v fun a w m => u a w (Or.symm m)).symm

end IU13B1.VisibleOrder
