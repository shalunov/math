import IU13BPriorTapeValue

namespace IU13B1.Prior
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


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h : V.obj} {env : Env V}
variable {α : Property}

open IU13B1.Bound
variable {yes : Bool}

theorem hearing [Countable V.obj] (M : Presentation Ω) (hx : real V x) (ph : Pairing V h)
    (ok : ∀ {G}, ∀ g : Generic Ω G, real (extension M g) (g.name σ))
    (rj : Rejects M h x p σ yes) :
    ∃ φ ψ T R, ∀ {H A U f l₀}, Fragment.Collapse V H A U f l₀ → V.isTrans H →
      V.mem T A → V.mem R A → φ ∈ l₀ → ψ ∈ l₀ → V.mem M.carrier A → V.mem M.edges A →
      V.mem (V.power M.carrier) A → V.mem p A → V.mem σ A →
      (∀ a ∈ tagged V h x, V.mem a A) →
      (∀ a ∈ tagged V h x, V.mem (tagName M a) A) → Preserved M h x p σ yes U f := by
  obtain ⟨φ,T,k⟩ := portable M (reply_test yes 0 1 2 3 4 5)
    (testimony hx ok rj) _ (listed M h x σ)
  obtain ⟨ψ,R,y⟩ := labels M (tagged V h x)
  refine ⟨φ,ψ,T,R,?_⟩
  intro H A U f l₀ c u t r i j ca ed pw a b d l
  apply unlabel c hx ph d (y c u r j ca d l)
  apply k c u t i ca ed pw a
  intro z m
  rcases List.mem_cons.mp m with rfl | n
  · exact b
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp n
  exact l v mv

theorem fold_tape (M : Presentation Ω) (z : Tape V M.carrier V.omega K σ) :
    ∃ θ Z₀, ∀ {H A U f l₀}, Fragment.Collapse V H A U f l₀ → V.isTrans H →
      V.mem Z₀ A → θ ∈ l₀ → V.mem M.carrier A → V.mem K A → V.mem σ A →
      Tape V (V.app f M.carrier) V.omega (V.app f K) (V.app f σ) := by
  let args := [M.carrier,V.omega,K,σ]
  obtain ⟨θ,Z₀,l⟩ := reflect_up (tape_up V) (dataSet V V.empty args)
  refine ⟨θ,Z₀,?_⟩
  intro H A U f l₀ c u t i a b d
  let s := push M.carrier (push V.omega (push K (fun _ => σ)))
  have m : Certificate.Inside V A s := by
    rintro (_|_|_|n)
    · exact a
    · exact c.hull.nat
    · exact b
    exact d
  have k (n) : s n ∈ args := by rcases n with _|_|_|n <;> simp [s,args,push]
  have w := l c u t i s m (fun n => (data_iff args).mpr (.inr (.inr (k n)))) z
  change Tape V _ (V.app f V.omega) _ _ at w
  rwa [fix_digits c c.hull.nat (fun _ m => m)] at w

end IU13B1.Prior
