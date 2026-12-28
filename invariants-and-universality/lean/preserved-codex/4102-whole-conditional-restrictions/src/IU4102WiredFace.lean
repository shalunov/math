import IU4102FreeSections
import IU4102PhysicalWire
import IU4102WiredSides
import IU4102WiredCentre
import IU4102OuterPostcopy
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o N X p u v e k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  h U₀ U D₀ D₂ P Q D A B Z n b d x s t y g M F V₂ V₃ c₂ p₁ p₃ q₃ q₁ z₀ : V}
variable {priv₀ local₀ local₂ : Prop}
variable {r f T Y₀ Y₂ : V}

structure WiredFace (w I z o k i j c₃ c₀ p₂ p₀ q₂ q₀ r f t h x D T D₀ D₂ : V) : Prop where
  free : FreeWing i j c₃ r f t D D₀
  mask : ∀ m n, m ∈ w → Incident c₀ n →
    (LinkBit D₂ i m n ↔ WingBit D₀ T i c₃ c₀ p₂ p₀ q₂ q₀ m n)
  read : LabelRead w I z o k h D₀ x

theorem WiredFace.move (H : ZF V) (ki : succ k i) (ia : i ∈ a)
    (face : WiredFace w I z o k i j c₃ c₀ p₂ p₀ q₂ q₀ r f t h x D T D₀ D₂)
    (same : ThroughRows k i j D₀ Y₀) (post : RawAfter a D₂ Y₂ k) :
    WiredFace w I z o k i j c₃ c₀ p₂ p₀ q₂ q₀ r f t h x D T Y₀ Y₂ :=
  ⟨face.free.through same,same.transportWingBits H ki ia post face.mask,face.read.through same⟩

theorem FreeWing.offSplit (H : ZF V) (ki : succ k i) (ij : succ i j)
    (off : OffSplit k D Y₀) (free : FreeWing i j c₃ r f t Y₀ D₀) :
    FreeWing i j c₃ r f t D D₀ := by
  have ik : i ≠ k := by intro eq; subst i; exact noSelfMem H k (succMem ki)
  have jk : j ≠ k := fun eq => asymm H (succMem ki) (eq ▸ succMem ij)
  exact ⟨fun m n h => (SameSplit.links (off _ ik) m n).trans (free.1 _ _ h),
    fun m n h => (SameSplit.links (off _ jk) m n).trans (free.2 _ _ h)⟩

#print axioms WiredFace.move
#print axioms FreeWing.offSplit
end IU4102.Native
