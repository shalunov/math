import IU13BOldLabels
import IU13BGraphs

/-! A real records the stem number and, for each positive cylinder
length, all cylinders meeting the finite set of commitments. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}

open IU13B.Numeric Primrec
open scoped Classical

def bitTest (b : Second) (k d x : ℕ) : Prop :=
  number b.s = k ∧ (d = 0 ∨ ∃ y ∈ b.H, Same d (sample x) y)

def serial (v : ℕ → Second) : C := fun n =>
  let a := Numeric.split n
  decide (bitTest (v a.1.1) a.1.2 a.2.1 a.2.2)

theorem serial_bit (v : ℕ → Second) (n : ℕ) :
    serial v n = true ↔ bitTest (v (Numeric.split n).1.1) (Numeric.split n).1.2
      (Numeric.split n).2.1 (Numeric.split n).2.2 := decide_eq_true_iff

theorem detect {b c : Second}
    (h : ∀ k d x, bitTest b k d x → bitTest c k d x) : b.H ⊆ c.H := by
  intro y hy
  by_contra no
  have witness (z : C) : ∃ i : ℕ, z ∈ c.H → y i ≠ z i := by
    by_contra! a
    exact no ((show y = z from funext fun i => (a i).2).symm ▸ (a 0).1)
  choose j e using witness
  let d := c.H.sup j + 1
  obtain ⟨_,k⟩ := h (number b.s) d (pack d y).val ⟨rfl,.inr ⟨_,hy,trunc d y⟩⟩
  obtain ⟨z,hz,w⟩ := k.resolve_left (Nat.succ_ne_zero _)
  have l : j z < d := Nat.lt_succ_of_le (Finset.le_sup hz)
  exact e z hz (((trunc d y) _ l).symm.trans (w _ l))

theorem serial_inj : Function.Injective serial := by
  intro v u h
  funext i
  have eq (k d x : ℕ) : bitTest (v i) k d x ↔ bitTest (u i) k d x := by
    obtain ⟨n,t⟩ := split_surj ((i,k),d,x)
    have a := (serial_bit v n).symm.trans ((h ▸ Iff.rfl : serial v n = true ↔ serial u n = true).trans
      (serial_bit u n))
    rw [t] at a
    exact a
  have l := number.injective ((eq (number (v i).s) 0 0).mp ⟨rfl,.inl rfl⟩).1
  have r : (v i).H = (u i).H :=
    Finset.Subset.antisymm (detect fun k d x => (eq k d x).mp) (detect fun k d x => (eq k d x).mpr)
  exact (show ∀ b c : Second, c.s = b.s → b.H = c.H → b = c by
    rintro ⟨s,t⟩ ⟨f,g⟩ e w
    change f = s at e
    change t = g at w
    rw [e,w]) _ _ l r

def query (a : Args) :=
  pair (digit a.1.1) (pair (digit a.1.2) (pair (width a.2.1) (tape (sample a.2.2))))

def questions : Z := range fun n => pair (digit n) (query (Numeric.split n))

theorem questions_mem (s : Ground) (sep : Separates s.M) (rep : Replaces s.M) :
    questions ∈ s.M := by
  have i := fst.comp (fst.comp split_PR)
  have k := snd.comp (fst.comp split_PR)
  have d := fst.comp (snd.comp split_PR)
  have x := snd.comp (snd.comp split_PR)
  have triv : PrimrecPred (fun n : ℕ => n = n) := Primrec.eq.comp Primrec.id Primrec.id
  apply image s sep rep triv ((digits s Primrec.id).pair
    ((digits s i).pair ((digits s k).pair ((widths s d).pair (samples s x)))))
  intro z
  simp [questions,mem_range,query]

theorem question_iff (n : ℕ) (z : Z) :
    pair (digit n) z ∈ questions ↔ z = query (Numeric.split n) := by
  constructor
  · intro m
    obtain ⟨i,l⟩ := mem_range.mp m
    obtain ⟨u,v⟩ := pair_inj.mp l
    obtain rfl := digit_inj u
    exact v.symm
  · rintro rfl
    exact mem_range.mpr ⟨n,rfl⟩

end IU13B.Factor
