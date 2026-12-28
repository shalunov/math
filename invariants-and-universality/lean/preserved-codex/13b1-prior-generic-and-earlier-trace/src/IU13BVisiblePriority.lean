import IU13BVisibleLeast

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

def Earlier (M : ZFCModel.{0}) (o d x s t : M.obj) :=
  (present M d x s ∧ present M d x t ∧ Before M o s t) ∨
  (¬present M d x s ∧ (present M d x t ∨ ∃ i j, M.atPair d s i ∧ M.atPair d t j ∧ M.mem i j))

theorem priority (md : M.Map d F M.omega) (hs : M.mem s F) (ht : M.mem t F) :
    Earlier M M.omega d x s t ↔ (present M d x s ∧ present M d x t ∧ Before M M.omega s t) ∨
      (¬present M d x s ∧ (present M d x t ∨ M.mem (M.app d s) (M.app d t))) := by
  unfold Earlier
  refine or_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl ⟨?_,?_⟩))
  · rintro ⟨_,_,a,b,k⟩
    rwa [map_at md a,map_at md b]
  exact fun k => ⟨_,_,(md.2 _ hs).2,(md.2 _ ht).2,k⟩

theorem prior_total (w : words M F) (md : M.Map d F M.omega) (inj : M.InjOn d F)
    (hs : M.mem s F) (ht : M.mem t F) (ne : s ≠ t) :
    Earlier M M.omega d x s t ∨ Earlier M M.omega d x t s := by
  rw [priority md hs ht,priority md ht hs]
  by_cases a : present M d x s
  · by_cases b : present M d x t
    · obtain ⟨_,hn,l⟩ := (w _).mp hs
      obtain ⟨_,hm,r⟩ := (w _).mp ht
      exact (trichotomy l r hn hm ne).imp (fun e => .inl ⟨a,b,e⟩) (fun e => .inl ⟨b,a,e⟩)
    exact .inr (.inr ⟨b,.inl a⟩)
  by_cases b : present M d x t
  · exact .inl (.inr ⟨a,.inl b⟩)
  have k := M.omega_ord.2.2 _ _ (md.2 _ hs).1 (md.2 _ ht).1
  exact (k.resolve_left fun e => ne (inj _ _ hs ht e)).imp (fun e => .inr ⟨a,.inr e⟩)
    (fun e => .inr ⟨b,.inr e⟩)

theorem prior_trans (w : words M F) (md : M.Map d F M.omega)
    (hs : M.mem s F) (ht : M.mem t F) (hu : M.mem u F)
    (a : Earlier M M.omega d x s t) (b : Earlier M M.omega d x t u) :
    Earlier M M.omega d x s u := by
  rw [priority md hs ht] at a
  rw [priority md ht hu] at b
  rw [priority md hs hu]
  rcases b with ⟨l,r,e⟩|⟨l,e⟩
  · rcases a with ⟨j,_,g⟩|⟨j,_⟩
    · obtain ⟨_,_,p⟩ := (w _).mp ht
      obtain ⟨_,_,q⟩ := (w _).mp hu
      exact .inl ⟨j,r,before_trans p q g e⟩
    exact .inr ⟨j,.inl r⟩
  obtain ⟨j,g⟩ := a.resolve_left (fun y => l y.2.1)
  exact .inr ⟨j,e.imp_right fun z => M.omega_ord.2.1 _ (md.2 _ hu).1 _ z _ (g.resolve_left l)⟩

end IU13B1.VisibleOrder
