import FixedRows
/-! Free slots 0 through 6 are the evaluated order graph, carrier,
decoder, real, antichain, enumeration and omega, respectively.
In particular the common-refinement quantifier is evaluated in the target. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.FixLabels
variable {V : ZFCModel.{0}}

def Maximal (A : Stock V) (E D : V.obj) :=
  InternalAnti A E D ∧ ∀ x, V.mem x A.Q → ∃ y, V.mem y D ∧ common V A.Q E x y

def commonF (Q E x y : ℕ) : Formula :=
  ex (both (.mem 0 (Q+1)) (both (entry (E+1) 0 (x+1)) (entry (E+1) 0 (y+1))))

theorem holds_common (V : ZFCModel.{0}) (s : ℕ → V.obj) (Q E x y : ℕ) :
    (commonF Q E x y).holds V.mem s ↔ common V (s Q) (s E) (s x) (s y) := by
  simp only [commonF,common,holds_ex,holds_both,holds_entry V.toSets _ V.laws,Formula.holds,push]

def maxF (Q E D : ℕ) : Formula :=
  both (subset D Q)
    (both (.all (.all (.imp (.mem 1 (D+2)) (.imp (.mem 0 (D+2))
      (.imp (commonF (Q+2) (E+2) 1 0) (.eq 1 0))))))
    (.all (.imp (.mem 0 (Q+1)) (ex (both (.mem 0 (D+2)) (commonF (Q+2) (E+2) 1 0))))))

theorem holds_max (V : ZFCModel.{0}) (s : ℕ → V.obj) (Q E D : ℕ) :
    (maxF Q E D).holds V.mem s ↔
    V.sub (s D) (s Q) ∧ anti V (s Q) (s E) (s D) ∧
      ∀ x, V.mem x (s Q) → ∃ y, V.mem y (s D) ∧ common V (s Q) (s E) x y := by
  simp only [maxF,subset,anti,holds_ex,holds_both,holds_common V,Formula.holds,push]
  rfl

def assertion : Formula :=
  both (subset 3 6) (both (entry 2 3 5) (both (rowsF 6 4 5) (maxF 1 0 4)))

def Decoded (A : Stock V) (E d r D R : V.obj) :=
  V.mem r (C V) ∧ V.atPair d r R ∧ Roster V D R ∧
    (∀ x, V.mem x D ↔ ∃ i, V.mem i V.omega ∧ V.atPair R i x) ∧ Maximal A E D

theorem holds_assertion (A : Stock V) (s : ℕ → V.obj)
    (q : s 1 = A.Q) (o : s 6 = V.omega) :
    assertion.holds V.mem s ↔ Decoded A (s 0) (s 2) (s 3) (s 4) (s 5) := by
  rw [assertion,holds_both,holds_both,holds_both,holds_entry _ _ V.laws,
    holds_rows V,holds_max V,q,o,rows_iff]
  have h : (subset 3 6).holds V.mem s ↔ V.mem (s 3) (C V) := by
    change V.sub (s 3) (s 6) ↔ _
    rw [o]
    exact (V.laws.power_spec _ _).symm
  rw [h]
  exact ⟨fun ⟨a,b,c,u,v,w⟩ => ⟨a,b,c,c.range_eq,⟨u,v⟩,w⟩,
    fun ⟨a,b,c,_,⟨u,v⟩,w⟩ => ⟨a,b,c,u,v,w⟩⟩

end IU13B2.Dyadic.FixLabels
