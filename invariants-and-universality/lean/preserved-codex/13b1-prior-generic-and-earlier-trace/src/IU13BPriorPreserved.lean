import IU13BPriorTestimony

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

def Preserved (M : Presentation Ω) (h x p σ : V.obj) (yes : Bool) (U f : V.obj) :=
  ∀ (N : ZFCModel.{0}) (e : Inclusion V N) I (G : Set V.obj),
    Induced V U (V.app f M.carrier) (V.app f M.edges) G →
    Visible e I G → V.app f p ∈ G →
    let r := interpret N I (e.j (V.app f σ))
    ValidCode N (e.j h) (e.j V.empty) (e.j (V.succ V.one)) r →
    sign yes (SyntaxTree.Evaluates N N.omega (N.power N.omega) (e.j h) (e.j V.empty)
      (e.j (V.succ V.one)) (e.j V.empty) r (e.j x))

theorem unlabel (c : Fragment.Collapse V H A U f l₀) (hx : real V x) (ph : Pairing V h)
    (i : ∀ a ∈ tagged V h x, V.mem a A)
    (l : ∀ a ∈ tagged V h x, Checked V (V.app f M.carrier) (V.app f a) (V.app f (tagName M a)))
    (k : Carries M p (ballotTest yes) (ballot M h x σ) U f) :
    Preserved M h x p σ yes U f := by
  intro N e I G u vis m
  let rd := fun a => interpret N I (e.j (V.app f a))
  have entry (a) (j : a ∈ tagged V h x) : rd (tagName M a) = e.j (V.app f a) :=
    Sparse.label vis m (u.valid _ m) (l _ j)
  have t : Reply N yes (rd (tagName M V.omega)) (rd (tagName M h))
      (rd (tagName M V.empty)) (rd (tagName M (V.succ V.one))) (rd σ) (rd (tagName M x)) :=
    k N e I G u vis m
  have z := V.laws.infinity.1.1
  have o : V.mem (V.succ V.one) V.omega := V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ z)
  rw [entry V.omega (by simp [tagged]),entry h (by simp [tagged]),entry V.empty (by simp [tagged]),
    entry (V.succ V.one) (by simp [tagged]),entry x (by simp [tagged]),
    fix_digits c c.hull.nat (fun _ m => m),e.natural,fix_pairing c (i _ (by simp [tagged])) ph,
    c.digit z,c.digit o,fix_digits c (i _ (by simp [tagged])) ((V.laws.power_spec _ _).mp hx)] at t
  exact (reply_iff yes (real_image e hx)).mp t

end IU13B1.Prior
