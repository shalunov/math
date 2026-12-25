import BHBasic
import UniformArrayCoreExact

/-! Unmarked embeddings. An external host has only the operations of the
chosen signature and the ambient Lie or associative laws. -/
namespace Blocks
universe u
open Cardinal IU.Root.Packing
open scoped Classical

structure Algebra (k : Type u) [Field k] where
  V : Type u
  add : AddCommGroup V
  mod : @Module k V _ add.toAddCommMonoid
  op : letI := add; letI := mod; V →ₗ[k] V →ₗ[k] V

attribute [instance] Algebra.add Algebra.mod

variable {k : Type u} [Field k]

def Embeds (G H : Algebra k) : Prop :=
  ∃ f : G.V →ₗ[k] H.V, Function.Injective f ∧
    ∀ x y, f (G.op x y) = H.op (f x) (f y)

def Budget (lie : Bool) (T : Set (Term k × Term k)) (n : ℕ) (μ a b q : Cardinal.{u})
    (internal : Bool) : Prop :=
  ∃ (J : Type u) (H : J → Algebra k), #J ≤ q ∧
    (∀ j, #(H j).V ≤ b ∧ Width.Law lie (H j).op ∧
        (internal = true → Member lie T n μ (H j).op)) ∧
    ∀ G : Algebra k, #G.V ≤ a → Member lie T n μ G.op → ∃ j, Embeds G (H j)

def Codes (G : Algebra k) {n : ℕ} {X : Type u} (D : (Fin (n+1) → X) → Bool) : Prop :=
  ∃ g : Fin (n+1) × X → G.V, ∀ x, word G.op n (fun i => g (i, x i)) ≠ 0 ↔ D x = true

theorem codes_transport {G H : Algebra k} {n : ℕ} {X : Type u}
    {D : (Fin (n+1) → X) → Bool} (read : Codes G D) (e : Embeds G H) : Codes H D := by
  obtain ⟨g,h⟩ := read
  obtain ⟨f,inj,mul⟩ := e
  refine ⟨f ∘ g, fun x => ?_⟩
  have eq := map_word f mul n (fun i => g (i,x i))
  change word H.op n (f ∘ fun i => g (i,x i)) ≠ 0 ↔ _
  rw [← eq, ← h x, ← map_zero f, ne_eq, inj.eq_iff]

/-- Read a table on arbitrary elements of an actual host. -/
noncomputable def hostRead (H : Algebra k) {b : Cardinal.{u}} (e : H.V ↪ Slot b)
    (n : ℕ) : IU.Root.Packing.Array (n+1) b Bitslot.{u} :=
  fun v => ⟨decide (word H.op n (fun i => Function.invFun e (v i)) ≠ 0)⟩

theorem hostRead_receives (H : Algebra k) {a b : Cardinal.{u}} (e : H.V ↪ Slot b)
    {n : ℕ} (D : IU.Root.Packing.Array (n+1) a Bitslot.{u})
    (read : Codes H (fun x => (D x).down)) :
    ArrayReceives D (hostRead H e n) := by
  obtain ⟨g,h⟩ := read
  refine ⟨fun i x => e (g (i,x)), fun v => ?_⟩
  apply ULift.ext
  change decide (word H.op n (fun i => Function.invFun e (e (g (i,v i)))) ≠ 0) = _
  have t : (fun i => Function.invFun e (e (g (i,v i)))) = fun i => g (i,v i) :=
    funext fun _ => Function.leftInverse_invFun e.injective _
  rw [t]
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (h v))

end Blocks
