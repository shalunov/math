import IU13BSkipAdmissible

namespace IU13B1.Skipped
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior

open IU13B1.Gap

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

open IU13B1.HullDecisions IU13B1.Motion
variable {A₀ : Stock V} {C' a' p' q' : V.obj}

open IU13B.ModelBT.Wadge.Rank
variable {A₂ B₂ C₂ D₂ X₂ Y₂ t₂ U₂ P₂ L₂ T₂ : W'.obj} {e : Inclusion V W'}

variable {g : V.obj}


theorem refute_local (p : Grid V π) (ma : V.Map a V.omega V.omega)
    (mb : V.Map b V.omega V.omega)
    (h : Refute V V.omega π V.empty V.one V.two A c f x y a b) :
    ∃ l, V.mem l V.omega ∧ ∀ x' y' a' b', V.Map a' V.omega V.omega → V.Map b' V.omega V.omega →
      same V l x x' → same V l y y' → extendsAt V l a a' → extendsAt V l b b' →
        Refute V V.omega π V.empty V.one V.two A c f x' y' a' b' := by
  obtain ⟨r,w,n,hb,hn,bad⟩ := h
  have h₀ := V.laws.infinity.1.1
  have h₁ : V.mem V.one V.omega := V.laws.infinity.1.2 _ h₀
  have h₂ : V.mem V.two V.omega := V.laws.infinity.1.2 _ h₁
  obtain ⟨_,x₀,x₁⟩ := p.total h₀ hn
  obtain ⟨_,y₀,y₁⟩ := p.total h₁ hn
  obtain ⟨_,a₀,a₁⟩ := p.total h₂ hn
  obtain ⟨_,d₀,l₀,i₀⟩ := Candidate.more hn hn
  obtain ⟨_,d₁,l₁,i₁⟩ := Candidate.more d₀ x₀
  obtain ⟨_,d₂,l₂,i₂⟩ := Candidate.more d₁ y₀
  obtain ⟨l,d₃,l₃,i₃⟩ := Candidate.more d₂ a₀
  refine ⟨l,d₃,?_⟩
  intro x' y' a' b' ma' mb' sx sy ea eb
  obtain ⟨r',w',hs⟩ := Candidate.split p mb'
  have eq (i) (m : V.mem i l) :=
    Candidate.locality p mb mb' hb hs (V.omega_ord.1 _ d₃ i m) (eb i m)
  have sub : V.sub n l := fun _ i => l₃ _ (l₂ _ (l₁ _ (l₀ _ i)))
  have nl := l₃ _ (l₂ _ (l₁ _ i₀))
  refine ⟨r',w',n,hs,hn,fun hh => bad ⟨Columns.finite_test hh.1 hs.1 hb.1
    (fun _ i => (eq _ (sub _ i)).1.symm) (fun _ i => (eq _ (sub _ i)).2.symm),?_⟩⟩
  have ha : V.atPair a n V.empty ↔ V.atPair a' n V.empty := by
    have hit {u} (mu : V.Map u V.omega V.omega) :
        V.atPair u n V.empty ↔ V.app u n = V.empty :=
      ⟨map_at mu,fun e => e ▸ (mu.2 _ hn).2⟩
    rw [hit ma,hit ma',ea _ nl]
  have hh' := hh.2
  unfold DisplayAt at hh' ⊢
  rw [read_grid p x₁,read_grid p y₁,read_grid p a₁] at hh' ⊢
  rwa [sx _ nl,sy _ nl,ha,(eq _ (l₃ _ (l₂ _ i₁))).1,(eq _ (l₃ _ i₂)).1,(eq _ i₃).1]

end IU13B1.Skipped
