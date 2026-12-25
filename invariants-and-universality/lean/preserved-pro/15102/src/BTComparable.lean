import BSheet
import BPack

/-! All shorter words are included in the table. The outer coordinates
are blocks, while every choice of labels within those blocks is recorded
in the value. -/
namespace Blocks
universe u
open InvariantsUniversality.Deletion.SupportPacking
variable {k D B L Y : Type u} [Field k] [AddCommGroup D] [Module k D]

def Comparable (S : Set (Sheet k D B L)) (n : ℕ) : Prop :=
  ∀ i j : S, ∀ r ≤ n, ∀ v : Fin (r+1) → B × L,
    (∀ t, (v t).1 ∈ i.val.region) → (∀ t, (v t).1 ∈ j.val.region) →
    i.val.entry r v = j.val.entry r v

namespace Sheet

abbrev Values (n : ℕ) (L D : Type u) := Fin (n+1) → (Fin (n+1) → L) → D × D

def encode (P : Sheet k D B L) (n : ℕ) (x : Fin (n+1) → B) : Values n L D :=
  fun r w => P.entry r.val fun i => (x (liftSlot r i), w (liftSlot r i))

def readers (lie : Bool) (T : Set (Term k × Term k)) (n : ℕ)
    (H : (Fin (n+1) → B) → Values n L D) : Set (Sheet k D B L) :=
  {P | P.Good lie T n ∧ ∀ v, (∀ t, v t ∈ P.region) → P.encode n v = H v}

theorem readers_comparable (lie : Bool) (T : Set (Term k × Term k)) (n : ℕ)
    (H : (Fin (n+1) → B) → Values n L D) : Comparable (readers lie T n H) n := by
  intro i j r hr v hi hj
  let s : Fin (n+1) := ⟨r,Nat.lt_succ_of_le hr⟩
  let x := padToWidth s (Prod.fst ∘ v)
  let w := padToWidth s (Prod.snd ∘ v)
  have active (P : Sheet k D B L) (h : ∀ t, (v t).1 ∈ P.region) : ∀ t, x t ∈ P.region := by
    intro t
    unfold x padToWidth
    split <;> exact h _
  have get (P : Sheet k D B L) : P.encode n x s w = P.entry r v := by
    unfold encode x w
    simp only [padToWidth_liftSlot, Function.comp_apply, Prod.mk.eta]
    rfl
  rw [← get i.val,← get j.val,i.property.2 x (active _ hi),j.property.2 x (active _ hj)]

theorem reindex_reads {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ}
    (P : Sheet k D B L) (R : Sheet k D Y L) (e : B ↪ Y)
    (H : (Fin (n+1) → Y) → Values n L D)
    (hr : R.Good lie T n) (region : R.region = Set.range e)
    (entry : ∀ r (v : Fin (r+1) → B × L),
      R.entry r (fun i => (e (v i).1,(v i).2)) = P.entry r v)
    (read : ∀ v, H (e ∘ v) = P.encode n v) : R ∈ readers lie T n H := by
  refine ⟨hr,?_⟩
  intro v hv
  rw [region] at hv
  choose u hu using hv
  rw [show v = e ∘ u from (funext hu).symm, read]
  funext r w
  exact entry r.val (fun i => (u (liftSlot r i),w (liftSlot r i)))

end Sheet
end Blocks
