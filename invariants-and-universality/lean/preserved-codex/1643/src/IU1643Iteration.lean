import Mathlib.SetTheory.Cardinal.Finsupp
import UnequalAxesExact

/-! A finite-support presentation of the Hechler iteration. At coordinate
i a condition stores a decided stem and a finite set of names for lower
bounds. The lower bounds are read with the order strictly below i.
An invalid name contributes only the zero bound. The order requires
decisions of the finitely many new inequalities in the stronger prefix. -/

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors

noncomputable section
open scoped Classical

abbrev I := Label (succ (ℵ₁ : Cardinal.{0}))
abbrev Cut := WithTop I
structure Cell where
  stem : List ℕ
  guards : Finset I

instance : Zero Cell := ⟨⟨[],∅⟩⟩
instance : Nontrivial Cell := ⟨⟨0,⟨[0],∅⟩,by intro h; cases h⟩⟩
abbrev P := I →₀ Cell
abbrev Rel := P → P → Prop
abbrev Line := {s : Set (P × ℕ) // s.Countable}
abbrev Name := ℕ → Line
abbrev Book := I → Name

def atN (s : List ℕ) (n : ℕ) := s[n]?.getD 0

def Read (r : Rel) (N : Name) (n : ℕ) (q : P) (m : ℕ) :=
  ∃ p, (p,m) ∈ (N n).val ∧ r q p

def Valid (r : Rel) (N : Name) :=
  (∀ (p : P) (n : ℕ), ∃ q m, r q p ∧ Read r N n q m) ∧
  (∀ (p : P) (n m l : ℕ), Read r N n p m → Read r N n p l → m = l)

def Move (D : Book) (r : Rel) (q : P) (new old : Cell) :=
  old.guards ⊆ new.guards ∧ old.stem.length ≤ new.stem.length ∧
  (∀ n, n < old.stem.length → atN new.stem n = atN old.stem n) ∧
  ∀ a ∈ old.guards, Valid r (D a) → ∀ n, old.stem.length ≤ n → n < new.stem.length →
    ∃ m, Read r (D a) n q m ∧ m ≤ atN new.stem n

local instance : WellFoundedRelation Cut := ⟨(· < ·),wellFounded_lt⟩

/-- Beyond the indicated cut all data are ignored. -/
def Ext (D : Book) (c : Cut) (q p : P) : Prop :=
  ∀ i : I, (hi : (i : Cut) < c) →
    Move D (Ext D (i : Cut)) q (q i) (p i)
termination_by c
decreasing_by exact hi

variable {D : Book} {p q s : P} {c d : Cut}

theorem ext_iff : Ext D c q p ↔ ∀ i : I, (i : Cut) < c →
    Move D (Ext D (i : Cut)) q (q i) (p i) := by
  rw [Ext]

theorem refl (D : Book) (c : Cut) (p : P) : Ext D c p p := by
  exact ext_iff.mpr fun i _ => ⟨Finset.Subset.refl _,le_rfl,fun _ _ => rfl,
    fun _ _ _ _ h h' => False.elim (h'.not_ge h)⟩

theorem restrict (h : Ext D c q p) (hd : d ≤ c) : Ext D d q p :=
  ext_iff.mpr fun i hi => ext_iff.mp h i (hi.trans_le hd)

theorem trans (h : Ext D c s q) (g : Ext D c q p) : Ext D c s p := by
  induction c using (wellFounded_lt (α := Cut)).induction generalizing s q p with
  | h c ih =>
    refine ext_iff.mpr fun i hi => ?_
    obtain ⟨a,b,u,v⟩ := ext_iff.mp h i hi
    obtain ⟨x,y,w,z⟩ := ext_iff.mp g i hi
    refine ⟨x.trans a, y.trans b, fun n hn => (u n (hn.trans_le y)).trans (w n hn), ?_⟩
    intro j hj good n lo high
    rcases lt_or_ge n (q i).stem.length with lt | ge
    · obtain ⟨m,⟨r,hr,hrq⟩,hm⟩ := z j hj good n lo lt
      exact ⟨m,⟨r,hr,ih _ hi (restrict h hi.le) hrq⟩,hm.trans_eq (u n lt).symm⟩
    · exact v j (x hj) good n ge high

theorem same (h : ∀ i : I, (i : Cut) < c → q i = p i) : Ext D c q p := by
  refine ext_iff.mpr (fun i hi => ?_)
  rw [h i hi]
  exact ⟨Finset.Subset.refl _,le_rfl,fun _ _ => rfl,
    fun _ _ _ _ a b => False.elim (b.not_ge a)⟩

theorem move_zero (D : Book) (r : Rel) (q : P) (x : Cell) : Move D r q x 0 := by
  refine ⟨Finset.empty_subset _, Nat.zero_le _, ?_, ?_⟩
  · exact fun n h => False.elim (Nat.not_lt_zero n h)
  · exact fun a h => False.elim (Finset.notMem_empty a h)

theorem refine_at {i : I} (h : Ext D i q p)
    (a : Move D (Ext D i) q (q i) (p i))
    (tailEq : ∀ j, i < j → q j = p j) : Ext D ⊤ q p := by
  refine ext_iff.mpr (fun j _ => ?_)
  rcases lt_trichotomy j i with l|rfl|g
  · exact ext_iff.mp h j (WithTop.coe_lt_coe.mpr l)
  · exact a
  · rw [tailEq j g]
    exact ⟨Finset.Subset.refl _,le_rfl,fun _ _ => rfl,
      fun _ _ _ _ x y => False.elim (y.not_ge x)⟩

theorem promise (D : Book) (p : P) (i a : I) :
    ∃ q, Ext D ⊤ q p ∧ a ∈ (q i).guards := by
  let q := p.update i ⟨(p i).stem, insert a (p i).guards⟩
  have e : q i = ⟨(p i).stem, insert a (p i).guards⟩ := by simp [q]
  have eq (j : I) (h : j ≠ i) : q j = p j := by simp [q,h]
  refine ⟨q,refine_at (i := i) (same fun j hj => eq j (WithTop.coe_lt_coe.mp hj).ne)
    ?_ (fun j hj => eq j hj.ne'), by rw [e]; exact Finset.mem_insert_self _ _⟩
  rw [e]
  exact ⟨Finset.subset_insert _ _,le_rfl,fun _ _ => rfl,
    fun _ _ _ _ x y => False.elim (y.not_ge x)⟩

end
end InvariantsUniversality.FixedMoving.Iteration
