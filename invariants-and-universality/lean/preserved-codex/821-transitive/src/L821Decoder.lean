import L821Responses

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

open Filter Topology

theorem pick_local {s : List ℕ → ℕ} {x : Tape} {h : List ℕ}
    (hx : x ∈ (requirements s).generic) (hh : x ∈ rawCylinder (track h)) (j : ℕ) :
    ∀ᶠ r in 𝓝 x, pickBlock s r h j = pickBlock s x h j := by
  classical
  let B := fun i => rawCylinder (track (turnPair s h j i))
  have e : ∃ i, x ∈ B i := (requirements s).generic_step hx (s:=h) hh j
  let k := Nat.find e
  have yes : ∀ᶠ r in 𝓝 x, r ∈ B k :=
    (rawCylinder_open' _).mem_nhds (Nat.find_spec e)
  have no : ∀ᶠ r in 𝓝 x, ∀ i ∈ Finset.range k, r ∉ B i := by
    apply (eventually_all_finset _).mpr
    intro i hi
    exact (rawCylinder_closed _).isOpen_compl.mem_nhds
      (show x ∈ (B i)ᶜ from Nat.find_min e (Finset.mem_range.mp hi))
  filter_upwards [yes,no] with r hr hn
  have d : ∃ i, r ∈ B i := ⟨k,hr⟩
  unfold pickBlock firstIndex
  rw [dite_eq_left e,dite_eq_left d]
  exact le_antisymm (Nat.find_min' d hr)
    (le_of_not_gt fun bad => hn _ (Finset.mem_range.mpr bad) (Nat.find_spec d))

theorem history_local {s : List ℕ → ℕ} {x : Tape} {u : List ℕ} (y : Tape)
    (hx : x ∈ (requirements s).generic) (hu : x ∈ rawCylinder (track u)) (n : ℕ) :
    ∀ᶠ r in 𝓝 x, greedyHist s r y u n = greedyHist s x y u n := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    have e := pick_local hx (greedy_cylinder s x y u hx hu n) (y n).toNat
    filter_upwards [ih,e] with r h k
    simp only [greedyHist,h,k]

theorem bit_local {s : List ℕ → ℕ} {x : Tape} (hx : x ∈ ⋂ n, bank s n) (n : ℕ) :
    ∀ᶠ r in 𝓝 x, categoryAnswer s r n = categoryAnswer s x n := by
  have c : x ∈ rawCylinder (track []) := by
    change tapePrefix x 0 = []
    simp
  filter_upwards [history_local blank821 (bank_generic hx) c (2*n+1+1)] with r e
  exact congrArg (fun h => decide ((zeroGet h (2*n+1)).unpair.2 = 1)) e

/-- A word certifies a positive answer if all internal inputs extending
it give that answer in the total greedy procedure. -/
def yesWords (M : Z) (s : List ℕ → ℕ) (n : ℕ) : Basis :=
  fun w => ∀ x : IC M, x.val ∈ rawCylinder w → categoryAnswer s x.val n = true

def answerBank (M : Z) (s : List ℕ → ℕ) (n : ℕ) := basicOpen (yesWords M s n)

theorem coded_answer {s : List ℕ → ℕ} (a : IFun z s) :
    openSequence M (answerBank M s) := by
  let x := IFun.snd z (ℕ × Word) (IC M)
  let w := (IFun.snd z ℕ Word).up (IC M)
  let n := (IFun.fst z ℕ Word).up (IC M)
  have b := a.greedy x (blank_in z) []
  have c := IFun.witnessBit (p:=fun t : (ℕ × Word) × IC M =>
    greedyPlay s t.2.val blank821 []) b n
  exact IPred.toOpen (B:=yesWords M s) ((w.readsWord x).imp c).all

theorem answer_eval {s : List ℕ → ℕ} {x : Tape} (u : realIn M x)
    (hx : x ∈ ⋂ n, bank s n) (n : ℕ) :
    categoryAnswer s x n = true ↔ x ∈ answerBank M s n := by
  constructor
  · intro h
    have t : {r | categoryAnswer s r n = true} ∈ 𝓝 x :=
      (bit_local hx n).mono fun _ e => e.trans h
    obtain ⟨O,sub,op,mem⟩ := mem_nhds_iff.mp t
    obtain ⟨k,_,l⟩ := InvariantsUniversality.JPCube.exists_prefix op mem 0
    refine ⟨tapePrefix x k,fun y hy => ?_,prefix_self_in_rawCylinder _ _⟩
    rw [rawCylinder_at'] at hy
    exact sub (l hy)
  · rintro ⟨w,b,h⟩
    exact b ⟨x,u⟩ h

end IU821Internal

