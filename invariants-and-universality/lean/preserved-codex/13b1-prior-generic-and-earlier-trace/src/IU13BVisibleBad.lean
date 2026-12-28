import IU13BVisiblePrefix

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

def Bad (M : ZFCModel.{0}) (o B s : M.obj) :=
  (∃ t, M.mem t B ∧ M.sub s t) ∧
  ∀ t, M.mem t B → M.sub s t → ∃ u, M.mem u B ∧ M.sub s u ∧ Before M o u t

theorem further (h : Bad M M.omega B s) :
    ∃ t, M.mem t B ∧ M.sub s t ∧ t ≠ s := by
  obtain ⟨t,b,l⟩ := h.1
  by_cases e : t = s
  · obtain ⟨u,y,z,p⟩ := h.2 _ b l
    exact ⟨u,y,z,fun w => not_before M t ((w.trans e.symm) ▸ p)⟩
  exact ⟨t,b,l,e⟩

theorem least_digit (w : words M F) (b₀ : M.sub B F) (hn : M.mem n M.omega)
    (l : M.Map s n M.omega) (h : Bad M M.omega B s) :
    ∃ t a, M.mem t B ∧ M.sub s t ∧ M.atPair t n a ∧
      ∀ u b, M.mem u B → M.sub s u → M.atPair u n b → ¬M.mem b a := by
  obtain ⟨t,b,k,e⟩ := further h
  obtain ⟨m,hm,r⟩ := (w _).mp (b₀ _ b)
  obtain ⟨A,z⟩ := M.cut M.omega (push B (push s (M.env n)))
    (fun p => ∃ t, M.mem t (p 1) ∧ M.sub (p 2) t ∧ M.atPair t (p 3) (p 0)) (by int16410)
  change ∀ a, M.mem a A ↔ M.mem a M.omega ∧ ∃ t, M.mem t B ∧ M.sub s t ∧ M.atPair t n a at z
  obtain ⟨y,j⟩ := r.2 _ (longer l r hn hm k e)
  obtain ⟨a,d,q⟩ := M.laws.foundation _ (nonempty_set ((z _).mpr ⟨y,t,b,k,j⟩))
  obtain ⟨ha,u,g,c,f⟩ := (z _).mp d
  exact ⟨u,a,g,c,f,fun v i hv p t' i' => q _ i' ((z _).mpr ⟨M.omega_ord.1 _ ha _ i',v,hv,p,t'⟩)⟩

end IU13B1.VisibleOrder
