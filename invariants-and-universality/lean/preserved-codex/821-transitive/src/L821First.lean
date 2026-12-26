import L821Run

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z} {z : ZFModel M}

variable {X Y W : Type} [GameData M X] [GameData M Y] [GameData M W]
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

open scoped Classical

theorem has_code (c : ClopenCode) : ∃ k, readBan k = c := ⟨storeBan c,ban_roundtrip c⟩
def banName (c : ClopenCode) := Nat.find (has_code c)
theorem read_name (c : ClopenCode) : readBan (banName c) = c := Nat.find_spec (has_code c)

theorem IFun.canonical {f : X → ℕ} (a : IFun z f) :
    IFun z (fun x => banName (readBan (f x))) := by
  let x := IFun.fst z ℕ ℕ
  let y := IFun.snd z ℕ ℕ
  let w := IFun.snd z (ℕ × ℕ) Word
  have r : IPred z (fun p : ℕ × ℕ => readBan p.2 = readBan p.1) :=
    (((y.up Word).inBan w).iff ((x.up Word).inBan w)).all.congr
      fun d => by change (∀ w, w ∈ readBan d.2 ↔ w ∈ readBan d.1) ↔ _; exact Finset.ext_iff.symm
  have least := IFun.least r (fun k => has_code (readBan k)) (x.lt y)
  exact least.comp a

def withBans (s : List ℕ → ℕ) (c : ℕ → ClopenCode) : ℕ → ℕ :=
  run s (fun i => banName (c i)) false

def firstGame (s : List ℕ → ℕ) : SelectionMeasureI :=
  fun n c => bitsOf (withBans s (fun k => if h : k < n then c ⟨k,h⟩ else ∅) (2*n))

theorem first_history (s : List ℕ → ℕ) (c : ℕ → ClopenCode) (n : ℕ) :
    measureSelectionBits (firstGame s) c n = bitsOf (withBans s c (2*n)) := by
  unfold measureSelectionBits firstGame withBans
  apply congrArg bitsOf
  apply run_response (side:=false) n
  intro k h
  have l : k < n := by
    change 2*k+1 < 2*n+0 at h
    omega
  simp [l]

theorem first_x (s : List ℕ → ℕ) (c : ℕ → ClopenCode) :
    evenX (withBans s c) = firstTape (firstGame s) c :=
  funext fun n => congrArg Prod.fst (first_history s c n).symm

theorem first_y (s : List ℕ → ℕ) (c : ℕ → ClopenCode) :
    evenY (withBans s c) = secondTape (firstGame s) c :=
  funext fun n => congrArg Prod.snd (first_history s c n).symm

theorem first_odd (s : List ℕ → ℕ) (c : ℕ → ClopenCode) :
    oddB (withBans s c) = c := by
  funext n
  have e : withBans s c (2*n+1) = banName (c n) := run_against s _ false n
  rw [oddB,e,read_name]

theorem eventually_internal (z : ZFModel M) {q : ℕ → ℕ} (n a : ℕ)
    (h : ∀ j ≥ n, q j = a) : playIn M q := by
  let i := IFun.id z ℕ
  have k := IFun.cond (i.lt (IFun.const z ℕ n))
    ((IFun.const z ℕ (before q n)).nth i) (IFun.const z ℕ a)
  apply IFun.play (z:=z)
  refine k.congr fun j => ?_
  by_cases l : j < n
  · simp [l,zeroGet,before]
  · simp [l,h j (le_of_not_gt l)]

def IWins (M R : Z) (A : Basis) (b : ℕ → ℕ) (s : List ℕ → ℕ) :=
  ∀ p, playIn M p → follows s false p → Solovay R A b p

theorem first_correct (z : ZFModel M) {R : Z} {A : Basis} {b : ℕ → ℕ} {s : List ℕ → ℕ}
    (h : strategyCode s ∈ M) (win : IWins M R A b s)
    {c : ℕ → ClopenCode} (ic : playIn M (fun i => banName (c i)))
    (l : measureLegalBans (scale b) c) :
    firstTape (firstGame s) c ∉ basicOpen A ∧
    holds R (firstTape (firstGame s) c) (secondTape (firstGame s) c) ∧
      ∀ i, firstTape (firstGame s) c ∉ (c i).carrier := by
  have q := win (withBans s c) (run_internal z h ic false) (run_follows _ _ _)
  rw [Solovay,first_odd,first_x,first_y] at q
  exact q l

theorem finite_avoidance (z : ZFModel M) {R : Z} {A : Basis} {b : ℕ → ℕ} {s : List ℕ → ℕ}
    (h : strategyCode s ∈ M) (win : IWins M R A b s) :
    FiniteAvoidance (firstGame s) (scale b) := by
  rintro c l ⟨m,pad⟩
  have q : playIn M (fun i => banName (c i)) :=
    eventually_internal z m (banName ∅) (fun i hi => congrArg banName (pad i hi))
  exact (first_correct z h win q l).2.2

theorem positive_projection (z : ZFModel M) {R : Z} {A : Basis} {b : ℕ → ℕ}
    {s : List ℕ → ℕ} (h : strategyCode s ∈ M) (win : IWins M R A b s) :
    fairHaar (measureSelectionProjection (firstGame s) (scale b)) ≠ 0 :=
  positive_of_finite (fun _ => pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp))) (finite_avoidance z h win)

end IU821Internal

