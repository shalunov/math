import IU611MartinCollapse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

theorem numberingIff : Numbering M b f ↔
    GraphOn M f b ∧ ∀ x v, M.atPair f x v →
      ∀ y, M.mem y v ↔ ∃ i, M.mem i b ∧ Prior M i x ∧ M.atPair f i y := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,fun x _ e y => ?_⟩
    obtain ⟨hx,rfl⟩ := val h e
    rw [k _ hx]
    apply exists_congr
    intro i
    exact and_congr_right fun hi => and_congr Iff.rfl
      ⟨fun e => e.symm ▸ h.2 _ hi,fun e => (val h e).2⟩
  rintro ⟨h,k⟩
  refine ⟨h,fun x hx y => ?_⟩
  rw [k _ _ (h.2 x hx)]
  apply exists_congr
  intro i
  exact and_congr_right fun hi => and_congr Iff.rfl
    ⟨fun e => (val h e).2,fun e => e.symm ▸ h.2 _ hi⟩

namespace Uniform
open IU611.F

def uPeak (x m i j : Nat) : Formula :=
  (conj (op x i j) (conj (ord i) (conj (ord j) (conj (sub i m) (conj (sub j m) (disj (.eq m i) (.eq m j)))))))

theorem uPeakH {ρ : Nat → M.obj} {x m i j : Nat}  :
    Formula.holds M.mem ρ (uPeak x m i j) ↔ Peak M (ρ x) (ρ m) (ρ i) (ρ j) := by
  simp only [uPeak, F.conjH, F.opH, F.ordH, F.subH, F.disjH, F.eqH, Peak]

def uLt3 (m i j n k l : Nat) : Formula :=
  (disj (.mem m n) (conj (.eq m n) (disj (.mem i k) (conj (.eq i k) (.mem j l)))))

omit z in
theorem uLt3H {ρ : Nat → M.obj} {m i j n k l : Nat}  :
    Formula.holds M.mem ρ (uLt3 m i j n k l) ↔ Lt3 M (ρ m) (ρ i) (ρ j) (ρ n) (ρ k) (ρ l) := by
  simp only [uLt3, F.disjH, F.memH, F.conjH, F.eqH, Lt3]

def uPrior (x y : Nat) : Formula :=
  (ex (ex (ex (ex (ex (ex (conj (uPeak (x+6) 5 4 3) (conj (uPeak (y+6) 2 1 0) (uLt3 5 4 3 2 1 0)))))))))

theorem uPriorH {ρ : Nat → M.obj} {x y : Nat}  :
    Formula.holds M.mem ρ (uPrior x y) ↔ Prior M (ρ x) (ρ y) := by
  simp only [uPrior, F.exH, push, F.conjH, uPeakH, uLt3H, Prior]

def uBox (d b : Nat) : Formula :=
  (.all (iffP (.mem 0 (b+1)) (ex (ex (ex (conj (uPeak 3 2 1 0) (.mem 2 (d+4))))))))

theorem uBoxH {ρ : Nat → M.obj} {d b : Nat}  :
    Formula.holds M.mem ρ (uBox d b) ↔ Box M (ρ d) (ρ b) := by
  simp only [uBox, F.allH, push, F.iffH, F.memH, F.exH, F.conjH, uPeakH, Box]

def uNumbering (b f : Nat) : Formula :=
  (conj (graphOn f b) (.all (.all (.imp (edge (f+2) 1 0) (.all (iffP (.mem 0 1) (ex (conj (.mem 0 (b+4)) (conj (uPrior 0 3) (edge (f+4) 0 1))))))))))

theorem uNumberingH {ρ : Nat → M.obj} {b f : Nat}  :
    Formula.holds M.mem ρ (uNumbering b f) ↔ Numbering M (ρ b) (ρ f) := by
  simp only [uNumbering, F.conjH, F.graphOnH, F.allH, push, F.impH, F.edgeH, F.iffH, F.memH, F.exH, uPriorH, numberingIff]

def uAddress (x t : Nat) : Formula :=
  (ex (ex (ex (conj (ord 2) (conj (uBox 2 1) (conj (uNumbering 1 0) (conj (.mem (x+3) 1) (edge 0 (x+3) (t+3)))))))))

theorem uAddressH {ρ : Nat → M.obj} {x t : Nat}  :
    Formula.holds M.mem ρ (uAddress x t) ↔ Address M (ρ x) (ρ t) := by
  simp only [uAddress, F.exH, push, F.conjH, F.ordH, uBoxH, uNumberingH, F.memH, F.edgeH, Address]

def uEncode (i j t : Nat) : Formula :=
  (ex (conj (op 0 (i+1) (j+1)) (uAddress 0 (t+1))))

theorem uEncodeH {ρ : Nat → M.obj} {i j t : Nat}  :
    Formula.holds M.mem ρ (uEncode i j t) ↔ Encode M (ρ i) (ρ j) (ρ t) := by
  simp only [uEncode, F.exH, push, F.conjH, F.opH, uAddressH, Encode]

def uAdd (x y t : Nat) : Formula :=
  (.all (iffP (.mem 0 (t+1)) (disj (.mem 0 (y+1)) (.eq 0 (x+1)))))

omit z in
theorem uAddH {ρ : Nat → M.obj} {x y t : Nat}  :
    Formula.holds M.mem ρ (uAdd x y t) ↔ Add M (ρ x) (ρ y) (ρ t) := by
  simp only [uAdd, F.allH, push, F.iffH, F.memH, F.disjH, F.eqH, L.Add]

def uTermStep (s i x Z U : Nat) : Formula :=
  (disj (conj (ord x) (uEncode Z x i)) (ex (ex (ex (ex (ex (conj (uEncode (U+5) 2 (i+5)) (conj (uEncode 4 3 2) (conj (edge (s+5) 4 1) (conj (edge (s+5) 3 0) (uAdd 1 0 (x+5))))))))))))

theorem uTermStepH {ρ : Nat → M.obj} {s i x Z U : Nat} (hZ : ρ Z = M.empty) (hU : ρ U = M.one) :
    Formula.holds M.mem ρ (uTermStep s i x Z U) ↔ TermStep M (ρ s) (ρ i) (ρ x) := by
  simp only [uTermStep, F.disjH, F.conjH, F.ordH, uEncodeH, F.exH, push, F.edgeH, uAddH, hZ, hU, TermStep]

def uStable (t s Z U : Nat) : Formula :=
  (.all (.all (.imp (edge (t+2) 1 0) (.imp (uTermStep (s+2) 1 0 (Z+2) (U+2)) (edge (s+2) 1 0)))))

theorem uStableH {ρ : Nat → M.obj} {t s Z U : Nat} (hZ : ρ Z = M.empty) (hU : ρ U = M.one) :
    Formula.holds M.mem ρ (uStable t s Z U) ↔ Stable M (ρ t) (ρ s) := by
  simp only [uStable, F.allH, push, F.impH, F.edgeH, uTermStepH, hZ, hU, Stable]

def uInterpret (i x Z U : Nat) : Formula :=
  (ex (conj (edge 0 (i+1) (x+1)) (.all (.imp (sub 0 1) (.imp (uStable 1 0 (Z+2) (U+2)) (edge 0 (i+2) (x+2)))))))

theorem uInterpretH {ρ : Nat → M.obj} {i x Z U : Nat} (hZ : ρ Z = M.empty) (hU : ρ U = M.one) :
    Formula.holds M.mem ρ (uInterpret i x Z U) ↔ Interpret M (ρ i) (ρ x) := by
  simp only [uInterpret, F.exH, push, F.conjH, F.edgeH, F.allH, F.impH, F.subH, uStableH, hZ, hU, Interpret]

end Uniform

end IU611.Martin
