import TreeRebuild
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

def Box (V : ZFCModel.{0}) (s m n w u v : V.obj) :=
  V.ordered (V.ordered s m) (V.ordered (V.ordered n w) (V.ordered u v))

theorem box_eq (h : Box V s m n w u v = Box V α β γ δ ε ζ) :
    s = α ∧ m = β ∧ n = γ ∧ w = δ ∧ u = ε ∧ v = ζ := by
  obtain ⟨a,b⟩ := ordered_inj (M := V) h
  obtain ⟨a₁,a₂⟩ := ordered_inj (M := V) a
  obtain ⟨k,l⟩ := ordered_inj (M := V) b
  exact ⟨a₁,a₂,(ordered_inj (M := V) k).1,(ordered_inj (M := V) k).2,ordered_inj (M := V) l⟩

theorem dBox (V : ZFCModel.{0}) (z s m n w u v : Nat) :
    V.D (fun e => e z = Box V (e s) (e m) (e n) (e w) (e u) (e v)) := by
  refine D.congr (P := fun e => ∃ i j k r, i = V.ordered (e s) (e m) ∧
    j = V.ordered (e n) (e w) ∧ k = V.ordered (e u) (e v) ∧
    r = V.ordered j k ∧ e z = V.ordered i r) ?_ (fun _ => by simp [Box])
  int16410

def Pad (V : ZFCModel.{0}) (w u : V.obj) :=
  ∀ i x, V.atPair u i x → V.sub x w

def Same (V : ZFCModel.{0}) (m w u v : V.obj) :=
  ∀ i x y, V.mem i m → V.atPair u i x → V.atPair v i y → MatchesWord V x y w

def Consistent (V : ZFCModel.{0}) (a f m n w u v : V.obj) :=
  ∀ i x y z t j, V.mem i m → V.atPair u i x → V.atPair v i y →
    V.atPair a z t → V.atPair f z j → V.mem j n →
    MatchesWord V x z w → MatchesWord V y t n

def Reject (V : ZFCModel.{0}) (o c a B₀ s m n u v : V.obj) :=
  ∀ t K p, V.mem p B₀ → p = V.ordered t K →
    ¬ Compare V o c a s K t K ∧
    (V.sub s t → Short V t n → ∃ i x y, V.mem i m ∧ V.atPair u i x ∧ V.atPair v i y ∧
      ¬ Tests V o c t s x y)

structure Frame (V : ZFCModel.{0}) (o c S a f B₀ s m n w u v : V.obj) : Prop where
  stem : V.mem s S
  arity : V.mem m o
  level : V.mem n o
  width : V.mem w o
  longer : V.sub n w
  inputs : V.Map u m c
  labels : V.Map v m c
  padX : Pad V w u
  padY : Pad V w v
  distinct : Distinct V m u
  agrees : Consistent V a f m n w u v
  reject : Reject V o c a B₀ s m n u v

def Node (V : ZFCModel.{0}) (o c S a f B₀ z : V.obj) :=
  ∃ s m n w u v, z = Box V s m n w u v ∧ Frame V o c S a f B₀ s m n w u v

def Step (V : ZFCModel.{0}) (x y : V.obj) :=
  ∃ s m n w u v l r p q, x = Box V s m n w u v ∧ y = Box V s m l r p q ∧
    l = V.succ n ∧ V.sub w r ∧ Same V m w u p ∧ Same V m w v q

structure Search (V : ZFCModel.{0}) (S a f B₀ T E : V.obj) : Prop where
  nodes : ∀ z, V.mem z T ↔ Node V V.omega (C V) S a f B₀ z
  links : V.Rel T T E (Step V)

end IU13B2.Dyadic.InternalTree
