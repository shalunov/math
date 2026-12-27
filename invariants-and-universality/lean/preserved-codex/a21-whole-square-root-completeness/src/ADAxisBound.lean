import ADWindow

/-! Every family of disjoint reads pays for all its wrong digits out
of the same error set, even if the family was chosen after the orbit. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel TraceGauge Decoration
open scoped Classical

variable {C : Code Letter} {x y : Tape Letter} {a : ℝ} {b c : ℕ}

def failureSites (C : Code Letter) (x y : Tape Letter) (b c : ℕ) :=
  ((Finset.range c).filter (fun i : ℕ => errors C x y i)).image (fun i : ℕ => (i:ℤ)) ∪
    ((Finset.range b).filter (fun i : ℕ => errors C x y (-i))).image (fun i : ℕ => -(i:ℤ))

theorem failure_budget (hf : forecasts C x y a) (b c : ℕ) :
    ((failureSites C x y b c).card : ℝ) ≤ (b+c:ℝ)*a := by
  have hk : (failureSites C x y b c).card ≤
      count C x y (fun i => i) c + count C x y (fun i => -i) b :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have he := Nat.cast_le (α:=ℝ) |>.mpr hk
  rw [Nat.cast_add] at he
  rw [add_comm,add_mul]
  exact he.trans (add_le_add (hf c).1 (hf b).2)

theorem failed {z : ℤ} (hz : errors C x y z) (hl : -(b:ℤ) < z) (hr : z < c) :
    z ∈ failureSites C x y b c := by
  apply Finset.mem_union.mpr
  rcases le_total 0 z with h|h
  · left
    refine Finset.mem_image.mpr ⟨z.toNat,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by omega),?_⟩,by omega⟩
    rwa [Int.toNat_of_nonneg h]
  right
  refine Finset.mem_image.mpr ⟨(-z).toNat,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (by omega),?_⟩,by omega⟩
  rwa [Int.toNat_of_nonneg (by omega),neg_neg]

variable {I : Type} {q : ℕ} {D : Finset I} {z : I → ℤ}

def packedReads (D : Finset I) (z : I → ℤ) (q b c : ℕ) :=
  (∀ i ∈ D, z i - q ≥ -(b:ℤ) ∧ z i < c) ∧
  ∀ i ∈ D, ∀ j ∈ D, ∀ k l : ℕ, k < q → l < q → z i - k = z j - l → i = j

theorem packed_mono {E : Finset I} (hp : packedReads D z q b c) (he : E ⊆ D) :
    packedReads E z q b c :=
  ⟨fun i hi => hp.1 i (he hi),fun i hi j hj => hp.2 i (he hi) j (he hj)⟩

theorem packed_budget (hf : forecasts C x y a) (hp : packedReads D z q b c) :
    (∑ i ∈ D, ((wrong C x y (z i) q).card : ℝ)) ≤ (b+c:ℝ)*a := by
  let U := D.sigma fun i => wrong C x y (z i) q
  have hw : U.card ≤ (failureSites C x y b c).card := by
    apply Finset.card_le_card_of_injOn (fun u => z u.1 - u.2)
    · rintro ⟨i,k⟩ hu
      obtain ⟨hi,hk⟩ := Finset.mem_sigma.mp hu
      obtain ⟨hm,hf'⟩ := Finset.mem_filter.mp hk
      have hk' : k < q := Finset.mem_range.mp hm
      obtain ⟨hl,hr⟩ := hp.1 i hi
      exact failed (z:=z i - k) hf' (by omega) (by omega)
    · rintro ⟨i,k⟩ hu ⟨j,l⟩ hv he
      obtain ⟨hi,hk⟩ := Finset.mem_sigma.mp hu
      obtain ⟨hj,hl⟩ := Finset.mem_sigma.mp hv
      change z i - k = z j - l at he
      have hij := hp.2 i hi j hj k l (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hl).1) he
      subst j
      have : k = l := by omega
      subst l
      rfl
  have hj := (Nat.cast_le.mpr hw).trans (failure_budget hf b c)
  rwa [show U.card = _ from Finset.card_sigma _ _, Nat.cast_sum] at hj

end ToralAbC.Nested.Descent.Shift
