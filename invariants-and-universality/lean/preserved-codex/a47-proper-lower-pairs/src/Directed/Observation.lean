import Directed.Overlap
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

open FirstJump.Internal.Estimates

/-- Equality in the measure algebra, tested on full events.
The equality relation itself must be definable for the simultaneous
sampling lemma. -/
def Same (c d : FullClass M) :=
  ∀ E, Region M E → (c E ↔ d E)

theorem Same.symm {c d : FullClass M} (h : Same c d) : Same d c :=
  fun E q => (h E q).symm

theorem Same.trans {c d e : FullClass M} (h : Same c d) (t : Same d e) : Same c e :=
  fun E q => (h E q).trans (t E q)

abbrev Obs (M : Model.{u}) := Real M → FullClass M

def StableAt (F : Obs M) (X : Real M) :=
  AE (fun S₀ => Same (F (join X S₀)) (F X))

def unionClass (F : Obs M) (I : M.obj) (n : N M) : FullClass M :=
  fun E => ∀ i, i < n → F (entry M I i) E

def arrayClass (F : Obs M) (L : N M → N M → Real M) (n : N M) : FullClass M :=
  fun E => ∀ i, i < n → ∀ k, F (L i k) E

/-- The strict overlap cut with a fixed observation sampler. One
common dyadic upper bound below 2^(-j) works on all null events of
the class. This is the singular mass formulation. -/
def CoversAt (μ : Real M → Real M) (j : N M) (C : FullClass M) :=
  ∃ k q, stretch q j < pow k ∧
    ∀ E, Region M E → C E → Ceiling (fun t => ¬E (μ t)) ⟨q,k⟩

variable {F : Obs M} {I : M.obj} {L : N M → N M → Real M} {μ : Real M → Real M}

theorem CoversAt.mono {A B : FullClass M} (t : AC A B) (h : CoversAt μ j A) :
    CoversAt μ j B := by
  obtain ⟨k,q,l,g⟩ := h
  exact ⟨k,q,l,fun E a v => g E a (t E a v)⟩

theorem copy_join (eq : ∀ i, i < n → ∀ k, Same (F (L i k)) (F (entry M I i))) :
    Same (arrayClass F L n) (unionClass F I n) := by
  intro E p
  exact ⟨fun h i l => (eq i l 0 E p).mp (h i l 0),
    fun h i l k => (eq i l k E p).mpr (h i l)⟩

theorem copy_precision (eq : ∀ i, i < n → ∀ k, Same (F (L i k)) (F (entry M I i))) :
    CoversAt μ j (arrayClass F L n) ↔ CoversAt μ j (unionClass F I n) :=
  have e := copy_join eq
  ⟨CoversAt.mono (fun E d => (e E d).mpr), CoversAt.mono (fun E d => (e E d).mp)⟩

/-- Both bounds for the same family. Each row of L can contain
the whole two-sided infinite list of the corresponding rectangle.
Neither a record bound nor an observation bound on that larger family
is requested as input. The prior is independent of L. -/
theorem simultaneous (d : Design M) (s : 0 < n) (t : n ≤ m)
    (bases : ∀ i, i < n → TLe C (entry M I i) ∧ Root J P (entry M I i) R)
    (coverage : CoversAt μ j (unionClass F I n)) :
    ∃ ρ : Mixture M, ρ.width = n ∧
      ∀ L : N M → N M → Real M, (∀ i, i < n → ∀ k,
        TLe (entry M I i) (L i k) ∧ J (L i k) = J (entry M I i) ∧
        Same (F (L i k)) (F (entry M I i))) →
      CoversAt μ j (arrayClass F L n) ∧
      (∀ i, i < n → ∀ k l, Same (F (L i k)) (F (L i l))) ∧
      ∀ i, i < n → ∀ k, ρ.overlap (d.persistent J P C (L i k)) m := by
  refine ⟨d.prior I R s,rfl,fun L q => ⟨?_,?_,?_⟩⟩
  · exact (copy_precision (L:=L) (F:=F) (I:=I) (fun i l k => (q i l k).2.2)).mpr coverage
  · exact fun i p k l => (q i p k).2.2.trans (q i p l).2.2.symm
  intro i l k
  exact d.prior_overlap s l t (bases i l).1 (q i l k).1 (q i l k).2.1.symm (bases i l).2
end Directed
