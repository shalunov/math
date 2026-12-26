import L821Solovay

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

def zeroGet (w : List ℕ) (i : ℕ) := w[i]?.getD 0

theorem IFun.nth {f : X → List ℕ} {g : X → ℕ} (a : IFun z f) (b : IFun z g) :
    IFun z (fun x => zeroGet (f x) (g x)) := by
  let i := IFun.snd z X ℕ
  have t := ((b.up ℕ).zip i).memOf (a.up ℕ)
  have r := ((a.len.le b).up ℕ).and (i.equal (IFun.const z _ (0:ℕ)))
  apply IFun.unique z (t.or r)
  intro x j
  change pair (nat (g x)) (nat j) ∈ listCode (f x) ∨
    ((f x).length ≤ g x ∧ j = 0) ↔ zeroGet (f x) (g x) = j
  rw [digit_mem,zeroGet]
  by_cases l : g x < (f x).length
  · simp [l,not_le.mpr l]
  · simp [l,le_of_not_gt l,eq_comm]

theorem IFun.snoc {f : X → List ℕ} {g : X → ℕ} (a : IFun z f) (b : IFun z g) :
    IFun z (fun x => f x ++ [g x]) := by
  let i := IFun.snd z X ℕ
  have t := IFun.cond (i.lt (a.len.up ℕ)) ((a.up ℕ).nth i) (b.up ℕ)
  have r := IFun.beforeOf
    (f:=fun x j => if j < (f x).length then zeroGet (f x) j else g x)
    t (a.len.add (IFun.const z X (1:ℕ)))
  refine r.congr fun x => nth_eq.mp ⟨by simp,fun j h => ?_⟩
  refine digit_mem.mpr ⟨by simpa using h,?_⟩
  by_cases l : j < (f x).length
  · simp [l,List.getElem_append_left,zeroGet]
  · have e : j = (f x).length := by omega
    subst j; simp

theorem IFun.half {f : X → ℕ} (a : IFun z f) : IFun z (fun x => f x / 2) := by
  let i := IFun.snd z X ℕ
  let d := i.add i
  apply IFun.unique z ((d.le (a.up ℕ)).and ((a.up ℕ).lt (d.add (IFun.const z _ (2:ℕ)))))
  intro x j
  change j+j ≤ f x ∧ f x < j+j+2 ↔ f x / 2 = j
  omega

theorem IFun.parity {f : X → ℕ} (a : IFun z f) (side : Bool) :
    IPred z (fun x => f x % 2 = side.toNat) := by
  refine (a.equal ((a.half.add a.half).add (IFun.const z X side.toNat))).congr ?_
  intro x; omega

theorem run_snoc (s : List ℕ → ℕ) (q : ℕ → ℕ) (side : Bool) (n : ℕ) :
    before (run s q side) (n+1) =
      before (run s q side) n ++ [move s q side n (before (run s q side) n)] := by
  rw [← run_eq,before,List.ofFn_succ_last]
  rfl

theorem IFun.runHist {s : List ℕ → ℕ} (hs : IFun z s) (side : Bool) :
    IFun z (fun t : IP M × ℕ => before (run s t.1.val side) t.2) := by
  let q := IFun.fst z (IP M) (List ℕ)
  let w := IFun.snd z (IP M) (List ℕ)
  have step := w.snoc (IFun.cond (w.len.parity side) (hs.comp w) (q.atPlay w.len.half))
  apply IFun.iter (p:=fun p : IP M => before (run s p.val side)) (IFun.const z _ ([] : List ℕ)) step
  · intro x; simp [before]
  · intro x i
    rw [run_snoc]
    simp only [before,List.length_ofFn]
    rfl

theorem IFun.runDigit {s : List ℕ → ℕ} (hs : IFun z s) (side : Bool) :
    IFun z (fun t : IP M × ℕ => run s t.1.val side t.2) := by
  let i := IFun.snd z (IP M) ℕ
  let p := IFun.fst z (IP M) ℕ
  exact (IFun.cond (i.parity side) (hs.comp (hs.runHist side)) (p.atPlay i.half)).congr
    fun _ => (run_eq _ _ _ _).symm

theorem run_internal (z : ZFModel M) {s : List ℕ → ℕ} (h : strategyCode s ∈ M)
    {q : ℕ → ℕ} (a : playIn M q) (side : Bool) : playIn M (run s q side) :=
  (((IFun.strat z h).runDigit side).comp
    ((IFun.const z ℕ (⟨q,a⟩ : IP M)).zip (IFun.id z ℕ))).play

theorem run_prefix {s : List ℕ → ℕ} {q r : ℕ → ℕ} {side : Bool} {m : ℕ}
    (e : ∀ k, 2*k + (!side).toNat < m → q k = r k) :
    ∀ j < m, run s q side j = run s r side j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro h
    rw [run_eq,run_eq s r]
    unfold move
    split
    · apply congrArg s
      exact congrArg List.ofFn (funext fun i => ih i i.isLt (i.isLt.trans h))
    · rename_i ne
      apply e
      cases side <;> simp only [Bool.not_true,Bool.not_false,
        Bool.toNat_false,Bool.toNat_true] at * <;> omega

theorem run_response {s : List ℕ → ℕ} {q r : ℕ → ℕ} {side : Bool} (i : ℕ)
    (e : ∀ k, 2*k + (!side).toNat < 2*i + side.toNat → q k = r k) :
    run s q side (2*i+side.toNat) = run s r side (2*i+side.toNat) := by
  rw [run_follows s q side i,run_follows s r side i]
  apply congrArg s
  exact congrArg List.ofFn (funext fun j => run_prefix e j j.isLt)

end IU821Internal

