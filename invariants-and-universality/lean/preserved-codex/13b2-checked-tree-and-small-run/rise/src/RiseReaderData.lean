import RiseBorelMap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

variable {K' E' : ZFCModel.{0}} {ι' : Inclusion V K'} {ν' : Inclusion V E'} {j' : Inclusion K' E'}

variable {A' : Stock V} {B' : V.Map f (C V) (C V)}


def ReaderData (V : ZFCModel.{0}) (π d r X Y v n K f : V.obj) :=
  BorelC V K ∧ (∀ t, V.mem t (C V) → (V.mem t K ↔ OnTrace V π d r X Y n (SetOf V t))) ∧
    BorelMap V f ∧ Scanner V π v f

theorem reader_data (π r X Y v n : V.obj) (i : V.mem d (C V)) :
    ∃ K f, ReaderData V π d r X Y v n K f := by
  obtain ⟨K,m,w⟩ := event_trace π r X Y n i
  obtain ⟨f,g,u⟩ := scanner V π v
  exact ⟨K,f,m,w,borel_map g,u⟩

def ReadsTrace (M : Presentation O) (A b π τ d r v X Y n p q : V.obj) :=
  ∀ {G} (g : Generic O G),
    let E := extension M g
    let j := checkInclusion M g
    (∃ K f, ReaderData E (j.j π) (j.j d) (j.j r) (j.j X) (j.j Y) (j.j v) (j.j n) K f) ∧
    ∃ t, E.mem t (C E) ∧ Transport j (Stream V b G) (SetOf E t) ∧
      ∀ K f, ReaderData E (j.j π) (j.j d) (j.j r) (j.j X) (j.j Y) (j.j v) (j.j n) K f →
        (q ∈ G → E.mem t K) ∧ (E.mem t K ↔ p ∈ G ∧ Hits V M.carrier M.edges A G) ∧
        (E.mem t K → E.mem (g.name τ) (C E) → g.name τ = E.app f t)

theorem reading_trace {M : Presentation O} (w : Setup M H A U f a b π τ d r v X Y Z forms)
    (s : Serves M A b π τ d r v X Y p q) :
    ∃ n, V.mem n V.omega ∧ V.app b n = p ∧ (∃ K f, ReaderData V π d r X Y v n K f) ∧
      ReadsTrace M A b π τ d r v X Y n p q := by
  obtain ⟨m,u,n,h,e,_⟩ := s
  refine ⟨_,h,e,reader_data _ _ _ _ _ _ w.read.tags,?_⟩
  intro G g E j
  obtain ⟨t,y,l,y₀,c,k,z,d₀⟩ := trace_read w h e g
  refine ⟨reader_data _ _ _ _ _ _ (old_real j w.read.tags),t,l,c,?_⟩
  intro K F data
  have eq := (data.2.1 _ l).trans z
  refine ⟨fun a => eq.mpr ⟨g.weaker _ a _ u,master_hits M m g a⟩,eq,?_⟩
  intro i r₀
  rw [d₀ ((data.2.1 _ l).mp i) r₀]
  apply E.laws.ext
  intro x
  by_cases a : E.mem x E.omega
  · exact (k _ a).trans (data.2.2.2 t l x a).symm
  exact iff_of_false (fun o => a ((E.laws.power_spec _ _).mp y₀ _ o))
    (fun o => a ((E.laws.power_spec _ _).mp (data.2.2.1.1.2 _ l).1 _ o))

theorem trace_reader (sys : System V P L T D₀ φ₀ ψ₀) (i : V.mem a V.omegaTwo)
    (k : Cut V P a Q) (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (c : Count V a) (τ : V.obj) (l : List Formula) (params : List V.obj) :
    ∃ k χ H A U f b π d r v X Y Z, Universe V k χ H ∧
      Setup M H A U f a b π τ d r v X Y Z l ∧ (∀ x ∈ params, V.mem x A) ∧
      Ready V P L A ∧ V.mem a A ∧
      ∀ p, V.mem p Q → V.mem p A → ∃ q, Serves M A b π τ d r v X Y p q ∧
        ∃ n, V.mem n V.omega ∧ V.app b n = p ∧ (∃ K f, ReaderData V π d r X Y v n K f) ∧
          ReadsTrace M A b π τ d r v X Y n p q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,w,u,e,m,j⟩ := cut_reader sys i k M a τ c l params
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,w,u,e,m,?_⟩
  intro p i a₀
  obtain ⟨q,z⟩ := j _ i a₀
  exact ⟨_,z,reading_trace w z⟩

end IU13B2.Dyadic.InternalTree.Rise
