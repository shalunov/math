import Transfer843
open IU823FO IU16410 Classical
noncomputable section
namespace IU843FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600
open IU842 (G NN Mass mass law sub allY fn members prob rep leM)

def SquareOpen (M : Model.{u}) (U : M.obj) :=
  (∀ p, M.mem p U → ∃ r t, M.mem r (C M) ∧ M.mem t (C M) ∧ p = M.ordered r t) ∧
  ∀ r t, M.atPair U r t → ∃ i : N M, ∀ a b, M.mem a (C M) → M.mem b (C M) →
    IU842.agrees i.v r a → IU842.agrees i.v t b → M.atPair U a b

/-- Domain exactly omega minus zero. At level i the tape section at
each representative has measure at most 1 / (2^i). -/
def RawTest (M : Model.{u}) (m F : M.obj) :=
  fn F (fun i => M.mem i M.omega ∧ i ≠ M.empty) (SquareOpen M) ∧
  ∀ (i : N M) U, G F i.v U → ∀ t, M.mem t (C M) →
    ∃ B, (∀ r, M.mem r B ↔ M.atPair U r t) ∧
      mass (sameZF M) m B ≤ Mass.real (fraction 1 i)

def Section (M : Model.{u}) (F r K : M.obj) :=
  ∀ t, M.mem t K ↔ M.mem t (C M) ∧ ∀ i U, G F i U → M.atPair U r t

def NoRawHit (M : Model.{u}) (m q τ : M.obj) :=
  ∀ F, RawTest M m F → ∃ Z, sub Z (C M) ∧ G m Z M.empty ∧
    ∀ r, M.mem r (C M) → ¬ M.mem r Z →
      ∃ K J, Section M F r K ∧ IU842.image q K J ∧ G τ J M.empty

def Bounding (M : Model.{u}) :=
  AD M → ∀ m, Coin M m → ∀ Y q τ,
    Maps M (C M) Y q → IU842.ontoCount M.omega Y q →
    prob M.empty M.omega (allY Y) Y τ → NoRawHit M m q τ →
    ∀ A g, M.sub A (C M) → ContinuousOn M A g → BoundedClasses M q τ A g

theorem nohit_transfer {m q τ ν : M.obj} (h : NoRawHit M m q τ)
    (e : ∀ J, G τ J M.empty → G ν J M.empty) : NoRawHit M m q ν := by
  intro F hf
  obtain ⟨Z,zc,gz,ok⟩ := h F hf
  refine ⟨Z,zc,gz,?_⟩
  intro r hr rz
  obtain ⟨K,J,sec,im,gj⟩ := ok r hr rz
  exact ⟨K,J,sec,im,e J gj⟩

/-- Any finite law whose positive integral fraction is dominated by
the original law inherits the same tests and exceptional sets. -/
theorem nohit_scaled {m q τ ν Y : M.obj} (h : NoRawHit M m q τ)
    (lt : law M.empty M.omega (allY Y) τ) (lv : law M.empty M.omega (allY Y) ν)
    {d : NN (sameZF M)} (pd : 0 < d)
    (bd : ∀ J, sub J Y → (mass (sameZF M) ν J).divN pd ≤ mass (sameZF M) τ J) :
    NoRawHit M m q ν := by
  apply nohit_transfer h
  intro J ht
  have jy := (lt.1.typed ht).1
  have e : mass (sameZF M) τ J = 0 := Mass.ext ((sameZF M).valMass lt ht)
  have le := bd J jy
  rw [e] at le
  have z := ((mass (sameZF M) ν J).divZeroIff pd).mp (le_antisymm le (Mass.nn _))
  have g := (sameZF M).atMass lv jy
  rw [z] at g
  exact g

end IU843FO
