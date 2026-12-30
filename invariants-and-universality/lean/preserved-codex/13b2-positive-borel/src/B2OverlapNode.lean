import B2RootedPath
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}

def pairedLevel (V : ZFCModel.{0}) (n a b f g z : V.obj) :=
  ∃ c d p h k q, c = V.ordered b f ∧ d = V.ordered a c ∧ p = V.ordered n d ∧
    h = V.ordered b g ∧ k = V.ordered a h ∧ q = V.ordered n k ∧ z = V.ordered p q

def taggedWord (V : ZFCModel.{0}) (n a b f : V.obj) :=
  V.ordered n (V.ordered a (V.ordered b f))

theorem pairedLevel.eq (p : pairedLevel V n a b f t₀ z) :
    z = V.ordered (taggedWord V n a b f) (taggedWord V n a b t₀) := by
  obtain ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := p
  rfl

theorem pairedLevel.make (V : ZFCModel.{0}) (n a b f t₀ : V.obj) :
    pairedLevel V n a b f t₀ (V.ordered (taggedWord V n a b f) (taggedWord V n a b t₀)) :=
  ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem pairedLevel.unique (p : pairedLevel V n a b f t₀ z)
    (q : pairedLevel V m a₀ b₀ f₀ w₀ z) :
    n = m ∧ a = a₀ ∧ b = b₀ ∧ f = f₀ ∧ t₀ = w₀ := by
  obtain ⟨r,s⟩ := ordered_inj (M := V) (p.eq.symm.trans q.eq)
  obtain ⟨rfl,u⟩ := ordered_inj (M := V) r
  obtain ⟨rfl,v⟩ := ordered_inj (M := V) u
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) v
  exact ⟨rfl,rfl,rfl,rfl,(ordered_inj (M := V) (ordered_inj (M := V)
    (ordered_inj (M := V) s).2).2).2⟩

def overlapStep (V : ZFCModel.{0}) (ω γ p q : V.obj) :=
  ∃ n a b f g m A B F G, pairedLevel V n a b f g p ∧ pairedLevel V m A B F G q ∧
    V.mem n ω ∧ (∀ i, V.mem i m ↔ V.mem i n ∨ i = n) ∧ V.sub a n ∧ V.sub b n ∧
    FunctionOn V f n γ ∧ FunctionOn V g n γ ∧ takeBits V A n a ∧ takeBits V B n b ∧
    V.sub f F ∧ V.sub g G


end IU13B2.Dyadic.InternalTree.Loom
