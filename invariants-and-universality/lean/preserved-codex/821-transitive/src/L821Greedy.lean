import L821Guards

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

def greedyHist (s : List ℕ → ℕ) (x y : Tape) (u : List ℕ) : ℕ → List ℕ
  | 0 => u
  | n+1 =>
    let h := greedyHist s x y u n
    turnPair s h (y n).toNat (pickBlock s x h (y n).toNat)

def greedyPlay (s : List ℕ → ℕ) (x y : Tape) (u : List ℕ) : ℕ → ℕ :=
  fun i => zeroGet (greedyHist s x y u (i+1)) i

theorem IFun.greedy {s : List ℕ → ℕ} (a : IFun z s) {x : X → IC M} (b : IFun z x)
    {y : Tape} (c : realIn M y) (u : List ℕ) :
    IFun z (fun t : X × ℕ => greedyPlay s (x t.1).val y u t.2) := by
  let state := IFun.snd z X (ℕ × List ℕ)
  let i := state.app1
  let h := state.app2
  let r := (IFun.const z (X × ℕ × List ℕ) (⟨y,c⟩ : IC M)).atReal i
  have j : IFun z (fun t : X × ℕ × List ℕ => (y t.2.1).toNat) := by
    refine r.asDigit.congr ?_
    intro t
    change (decide (y t.2.1 = true)).toNat = _
    cases y t.2.1 <;> rfl
  have step := (i.add (IFun.const z _ (1:ℕ))).zip
    (a.turn h j (a.pick (b.up _) h j))
  have hist := IFun.iter (p:=fun t n => (n,greedyHist s (x t).val y u n))
    (IFun.const z X ((0:ℕ),u)) step (fun _ => rfl) (fun _ _ => rfl)
  let k := IFun.snd z X ℕ
  exact (hist.app2.comp ((IFun.fst z X ℕ).zip (k.add (IFun.const z _ (1:ℕ))))).nth k

theorem greedy_in {s : List ℕ → ℕ} (a : IFun z s) {x y : Tape} (b : realIn M x)
    (c : realIn M y) (u : List ℕ) : playIn M (greedyPlay s x y u) := by
  have d := a.greedy (IFun.id z (IC M)) c u
  exact (d.comp ((IFun.const z ℕ (⟨x,b⟩ : IC M)).zip (IFun.id z ℕ))).play

variable (s : List ℕ → ℕ) (x y : Tape) (u : List ℕ)

theorem greedy_length (n : ℕ) :
    (greedyHist s x y u n).length = u.length + 2*n := by
  induction n with
  | zero => simp [greedyHist]
  | succ n ih =>
    simp only [greedyHist,turnPair,List.length_append,List.length_cons,List.length_nil,ih]
    omega

theorem greedy_prefix {m n : ℕ} (l : m ≤ n) :
    (greedyHist s x y u m).IsPrefix (greedyHist s x y u n) := by
  induction n, l using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ n _ ih =>
    refine ih.trans ?_
    rw [greedyHist,turnPair,List.append_assoc]
    exact ⟨_,rfl⟩

theorem greedy_stable {i n : ℕ} (h : i < (greedyHist s x y u n).length) :
    greedyPlay s x y u i = (greedyHist s x y u n)[i] := by
  let m := max (i+1) n
  have a := List.prefix_iff_getElem.mp (greedy_prefix s x y u (le_max_left (i+1) n))
  have b := List.prefix_iff_getElem.mp (greedy_prefix s x y u (le_max_right (i+1) n))
  have hi : i < (greedyHist s x y u (i+1)).length := by rw [greedy_length]; omega
  exact (show greedyPlay s x y u i = (greedyHist s x y u (i+1))[i] from
    by simp [greedyPlay,zeroGet,hi]).trans ((a.2 i hi).trans (b.2 i h).symm)

theorem greedy_initial (n : ℕ) :
    before (greedyPlay s x y u) (greedyHist s x y u n).length = greedyHist s x y u n := by
  apply List.ext_getElem
  · simp [before]
  intro i _ l
  simpa [before] using greedy_stable s x y u l

theorem greedy_cylinder (hx : x ∈ (requirements s).generic) (hu : x ∈ rawCylinder (track u))
    (n : ℕ) : x ∈ rawCylinder (track (greedyHist s x y u n)) := by
  induction n with
  | zero => exact hu
  | succ n ih => exact pick_hits hx ih _

theorem greedy_realizes (hx : x ∈ (requirements s).generic) (hu : x ∈ rawCylinder (track u)) :
    catX (greedyPlay s x y u) = x := by
  funext i
  have l : i+1 ≤ (greedyHist s x y u (i+1)).length := by rw [greedy_length]; omega
  have p := (list_incl _ _).mp (before_mono (p:=greedyPlay s x y u) l)
  rw [greedy_initial] at p
  have m := tail_prefix_forces_cylinder (track_mono p) (greedy_cylinder s x y u hx hu (i+1))
  have q : i+1 ≤ (track (before (greedyPlay s x y u) (i+1))).length := by
    simpa only [before,List.length_ofFn] using track_len (before (greedyPlay s x y u) (i+1))
  exact (pad_agrees m q i (Nat.lt_succ_self _)).symm

end IU821Internal

