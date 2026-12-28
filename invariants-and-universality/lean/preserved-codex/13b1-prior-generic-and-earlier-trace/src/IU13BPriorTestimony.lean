import IU13BPriorSigned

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

def tagged (V : ZFCModel.{0}) (h x : V.obj) :=
  [V.omega,h,V.empty,V.succ V.one,x]

noncomputable def ballot (M : Presentation Ω) (h x σ : V.obj) :=
  Decode.vec (tagName M V.omega) (tagName M h) (tagName M V.empty)
    (tagName M (V.succ V.one)) σ (tagName M x)

def ballotTest (yes : Bool) : Property :=
  fun V s => Reply V yes (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)

theorem testimony (m : real V x) (ok : ∀ {G}, ∀ g : Generic Ω G, real (extension M g) (g.name σ))
    (rj : Rejects M h x p σ yes) :
    Forces M p (ballotTest yes) (ballot M h x σ) := by
  intro G g k
  let e := checkInclusion M g
  let N := extension M g
  change Reply N yes (e.j V.omega) (e.j h) (e.j V.empty) (e.j (V.succ V.one)) (g.name σ) (e.j x)
  rw [e.natural]
  apply (reply_iff _ (real_image e m)).mpr
  exact fun v => rj g k ⟨ok g,v⟩

theorem listed (M : Presentation Ω) (h x σ : V.obj) (i : Nat) :
    ballot M h x σ i ∈ σ :: (tagged V h x).map (tagName M) := by
  rcases i with _|_|_|_|_|n <;> simp [ballot,tagged,Decode.vec,push]

end IU13B1.Prior
