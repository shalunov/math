import IU13BPriorHearing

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

def Contrary (M : Presentation Ω) (h x p K : V.obj) (yes : Bool) (U f : V.obj) :=
  ∀ (N : ZFCModel.{0}) (e : Inclusion V N) I (G : Set V.obj),
    Induced V U (V.app f M.carrier) (V.app f M.edges) G →
    Visible e I G → V.app f p ∈ G → ∀ r, real N r →
    ValidCode N (e.j h) (e.j V.empty) (e.j (V.succ V.one)) r →
    (∀ n, V.mem n V.omega →
      (N.mem (e.j n) r ↔ Bank13B2.read V G (V.app f K) n)) →
    sign yes (SyntaxTree.Evaluates N N.omega (N.power N.omega) (e.j h) (e.j V.empty)
      (e.j (V.succ V.one)) (e.j V.empty) r (e.j x))

theorem contrary (w : Preserved M h x p σ yes U f)
    (z : Tape V (V.app f M.carrier) V.omega (V.app f K) (V.app f σ)) :
    Contrary M h x p K yes U f := by
  intro N e I G u vis m r real' can read
  have eq : interpret N I (e.j (V.app f σ)) = r := by
    apply N.laws.ext
    intro y
    rw [tape_value z u.valid vis]
    constructor
    · rintro ⟨n,b,rfl,s⟩
      exact (read n b).mpr s
    intro t
    obtain ⟨n,b,rfl⟩ := (Reading.digit e _).mp ((N.laws.power_spec _ _).mp real' _ t)
    exact ⟨n,b,rfl,(read _ b).mp t⟩
  have q := w N e I G u vis m
  rw [eq] at q
  exact q can

end IU13B1.Prior
