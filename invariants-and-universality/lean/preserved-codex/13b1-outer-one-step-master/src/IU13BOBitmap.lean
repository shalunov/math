import IU13BOReader

/-! Number finite subfamilies of an enumerated set by natural bit masks.
Different indices may name the same element of the underlying set. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}

theorem finite_image {α : Type} [Finite α] (f : α → Z) : Finite ↥(range f) := by
  let k : α → ↥(range f) := fun a => ⟨_,mem_range.mpr ⟨a,rfl⟩⟩
  apply Finite.of_surjective k
  rintro ⟨p,h⟩
  obtain ⟨i,rfl⟩ := mem_range.mp h
  exact ⟨i,rfl⟩

def bitmap (f : ℕ → Z) (i : ℕ) :=
  range fun j : {j : ℕ // sample i j = true} => f j.val

theorem bitmap_iff (f : ℕ → Z) (i : ℕ) (y : Z) :
    y ∈ bitmap f i ↔ ∃ j ∈ tape (sample i), pair j y ∈ seqCode f := by
  constructor
  · intro h
    obtain ⟨j,rfl⟩ := mem_range.mp h
    exact ⟨_,(mem_tape _ _).mpr j.property,(seqCode_iff _ _ _).mpr rfl⟩
  · rintro ⟨j,h,p⟩
    obtain ⟨k,rfl⟩ := mem_range.mp h
    exact mem_range.mpr ⟨k,((seqCode_iff _ _ _).mp p).symm⟩

theorem bitmap_small (f : ℕ → Z) (i : ℕ) : bitmap f i ∈ pool (range f) := by
  have small : Finite {j : ℕ // sample i j = true} := by
    let h : {j : ℕ // sample i j = true} → Fin (i+1) := fun j => ⟨j.val,by
      by_contra l
      have e : i < 2 ^ j.val := lt_trans (Nat.lt_of_succ_le (Nat.le_of_not_lt l))
        Nat.lt_two_pow_self
      have k : i.testBit j.val = true := j.property
      rw [Nat.testBit_lt_two_pow e] at k
      contradiction⟩
    exact Finite.of_injective h (fun _ _ e => Subtype.ext (congrArg Fin.val e))
  refine pool_iff.mpr ⟨?_,finite_image _⟩
  intro z hz
  obtain ⟨j,rfl⟩ := mem_range.mp hz
  exact mem_range.mpr ⟨_,rfl⟩

theorem bitmap_exhaust (f : ℕ → Z) {Y : Z} (h : Y ∈ pool (range f)) :
    ∃ i, bitmap f i = Y := by
  obtain ⟨sub,small⟩ := pool_iff.mp h
  let := Fintype.ofFinite ↥Y
  choose j hj using fun y : ↥Y => mem_range.mp (sub y.property)
  let d := Finset.univ.sup j + 1
  let x : C := fun i => decide (f i ∈ Y)
  let n := (pack d x).val
  refine ⟨n,ZFSet.ext fun y => ?_⟩
  constructor
  · intro k
    obtain ⟨t,rfl⟩ := mem_range.mp k
    have b : sample n t.val = true := t.property
    have l : t.val < d := by
      by_contra! w
      have e : n < 2 ^ t.val := (pack d x).isLt.trans_le (Nat.pow_le_pow_right (by decide) w)
      change n.testBit t.val = true at b
      rw [Nat.testBit_lt_two_pow e] at b
      contradiction
    exact of_decide_eq_true ((trunc d x t.val l).symm.trans b)
  · intro m
    let t : ↥Y := ⟨y,m⟩
    have l : j t < d := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ t))
    have e : sample n (j t) = true := (trunc d x _ l).trans
      (decide_eq_true (show f (j t) ∈ Y by rw [hj]; exact t.property))
    exact mem_range.mpr ⟨⟨j t,e⟩,hj t⟩

theorem masks_mem (g : Ground) (sep : Separates g.M) (rep : Replaces g.M) :
    seqCode (tape ∘ sample) ∈ g.M := by
  have triv : PrimrecPred (fun n : ℕ => n = n) := Primrec.eq.comp Primrec.id Primrec.id
  apply image g sep rep triv ((digits g Primrec.id).pair (samples g Primrec.id))
  intro z
  simp [seqCode,mem_range]

end IU13B.Outer
