import Directed.Upper
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Design
variable {d : Design M} {I : M.obj} {F : Obs M} {μ : Real M → Real M}

def Reads (d : Design M) (J : Real M → M.obj) (P C : Real M) (I : M.obj)
    (R Z : Real M) (i k l : N M) :=
  d.decode J P C (d.saved I R Z i 0 k) (d.saved I R Z i 1 l) =
    some (d.outputs (entry M I i) R (d.slot I R Z i 0 k) (d.slot I R Z i 1 l) Z)

def Trouble (d : Design M) (P : Real M) (I : M.obj) (R Z : Real M) (n : N M) :=
  ∃ i, i < n ∧ ∃ k l, d.Inactive P (d.batch I R Z i) k l ∨ d.Common (d.batch I R Z i) k l

theorem reading (ad : AD M) (h : High J P C)
    (u : ∀ i, i < n → TLe C (entry M I i) ∧ Root J P (entry M I i) R)
    (w : ∀ i, i < n → d.Good J F R (d.batch I R Z i)) :
    d.Trouble P I R Z n ∨
      ∀ i, i < n → ∀ k l, d.Reads J P C I R Z i k l ∧
        d.Exact J P C (d.saved I R Z i 0 k) (d.saved I R Z i 1 l) := by
  apply or_iff_not_imp_left.mpr
  intro g i e k l
  let a := d.batch I R Z i
  let j := d.slot I R Z i 0 k
  let m := d.slot I R Z i 1 l
  have t := w i e
  have z := (Classical.choice t.1).decide ad h t.2.1 (u i e).1 t.2.2.2.1
    (t.coherent (u i e).2) j m
  have r := (z.resolve_left fun y => g ⟨i,e,j,m,.inl y⟩).resolve_left
    fun y => g ⟨i,e,j,m,.inr y⟩
  have v : d.outputs (entry M I i) R j m Z = d.report a j m :=
    congrArg (fun r => {d.report a j m with root := r}) t.2.2.1.symm
  rw [Reads,saved_left,saved_right,v]
  exact ⟨r,_,r,rfl,rfl⟩

/-- Deterministic conclusions on the same chart draw for all bases.
The two law inequalities and the disjointness hold even in the presence
of a spectral or meet obstruction. No lower-row recovery is used. -/
def Result (d : Design M) (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M)
    (P C B T R Z : Real M) (I : M.obj) (n m j : N M) (ρ : Mixture M) :=
  (∀ i, i < n → ∀ k, inFiber J B (join P R) (join T (Program.readout Z d.bits))
      (d.retained I R Z i k)) ∧
  (∀ i, i < n → ∀ j, j < n → ∀ s t k l,
    degree (d.saved I R Z i s k) = degree (d.saved I R Z j t l) → i = j ∧ s = t ∧ k = l) ∧
  CoversAt μ j (arrayClass F (d.retained I R Z) n) ∧
  (∀ i, i < n → ∀ k l, Same (F (d.retained I R Z i k)) (F (d.retained I R Z i l))) ∧
  (∀ i, i < n → ∀ k, ρ.overlap (d.persistent J P C (d.retained I R Z i k)) m) ∧
  (d.Trouble P I R Z n ∨ ∀ i, i < n → ∀ k l, d.Reads J P C I R Z i k l ∧
    d.Exact J P C (d.saved I R Z i 0 k) (d.saved I R Z i 1 l))

/-- Equal-mixture comparison on the explicit thinned arrays. The entire
distribution over names, tape and index pairs is chosen before Z. -/
theorem rectangle_law (d : Design M) (ad : AD M) (h : High J P C)
    (p : TLe C B) (r : MartinLof P R) (s : 0 < n) (t : n ≤ m)
    (base : ∀ i, i < n → inFiber J B (join P R) T (entry M I i))
    (coverage : CoversAt μ j (unionClass F I n)) :
    ∃ ρ : Mixture M, ρ.width = n ∧ ∀ Z,
      (∀ i, i < n → d.Good J F R (d.batch I R Z i)) →
      d.Result J F μ P C B T R Z I n m j ρ := by
  have u (i) (l : i < n) : TLe C (entry M I i) ∧ Root J P (entry M I i) R :=
    ⟨p.trans (base i l).1,r,(base i l).2.1⟩
  obtain ⟨ρ,e,v⟩ := simultaneous d s t u coverage
  refine ⟨ρ,e,fun Z w => ?_⟩
  obtain ⟨c,a,b⟩ := v (d.retained I R Z) (fun i l => (w i l).retains)
  exact ⟨fun i l => (w i l).fiber h p (base i l),
    fun _ x _ y _ _ _ _ => disjoint h u w x y,c,a,b,reading ad h u w⟩

end Design
end Directed
