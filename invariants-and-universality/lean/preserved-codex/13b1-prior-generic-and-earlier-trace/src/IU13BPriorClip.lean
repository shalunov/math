import IU13BPriorPaired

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

def clip (n : Nat) : Formula → Formula
  | .eq i j => .eq i j
  | .mem i j => .mem i j
  | .bot => .bot
  | .imp p q => .imp (clip n p) (clip n q)
  | .all p => .all (.imp (.mem 0 (n+1)) (clip (n+1) p))

theorem clip_full (s : Env V) (i : Nat) (sub : V.sub (s i) H) (φ : Formula) :
    Fragment.Sat V H s (clip i φ) ↔ Candidate.Sat V (s i) V.mem s φ := by
  induction φ generalizing s i with
  | eq | mem | bot => exact Iff.rfl
  | imp _ _ h k => exact imp_congr (h _ _ sub) (k _ _ sub)
  | all φ ih =>
    have u (x) := ih (push x s) (i+1) sub
    exact ⟨fun t x m => (u x).mp (t x (sub _ m) m),fun t x _ m => (u x).mpr (t x m)⟩

theorem clip_small (c : Fragment.Collapse V H A U f l₀) (s : Env V) (i : Nat)
    (m : ∀ n, V.mem (s n) A) (φ : Formula) :
    Fragment.Sat V A s (clip i φ) ↔ Candidate.Sat V (V.app f (s i)) V.mem (V.app f ∘ s) φ := by
  induction φ generalizing s i with
  | eq k j => exact ⟨congrArg (V.app f),c.injective _ _ (m k) (m j)⟩
  | mem k j => exact (c.reflects (m k) (m j)).symm
  | bot => exact Iff.rfl
  | imp _ _ h k => exact imp_congr (h _ _ m) (k _ _ m)
  | all p ih =>
    have step (x) (a : V.mem x A) :
        Fragment.Sat V A (push x s) (clip (i+1) p) ↔
        Candidate.Sat V (V.app f (s i)) V.mem (push (V.app f x) (V.app f ∘ s)) p := by
      have k := ih (push x s) (i+1) (by rintro (_|n); exact a; exact m n)
      rwa [show V.app f ∘ push x s = push (V.app f x) (V.app f ∘ s)
        from by funext n; cases n <;> rfl] at k
    constructor
    · intro q z hz
      obtain ⟨x,a,b,rfl⟩ := (c.graph.image (m i)).mp hz
      exact (step x a).mp (q x a b)
    exact fun q x a b => (step x a).mpr (q _ ((c.reflects a (m i)).mpr b))

end IU13B1.Prior
