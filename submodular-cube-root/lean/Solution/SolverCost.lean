import Solution.Bounded

/-! Polynomial bounds for one normalized halfspace search. We distinguish
the charged run, its bit tariff and the widths of the repaired outputs.
The lists may contain repeats and need not enumerate every coordinate. -/
namespace Cube.Fit.Norm
open Descent Descent.Bits Coin
variable {b n m : ℕ}

def maxDim (n m : ℕ) := 2*m*n + m^3
def maxRows (n m : ℕ) := 1 + m*(2+n+m) + m^3*n
def maxPrec (n : ℕ) := 1000*(n+1)
def maxK (n m : ℕ) :=
  maxPrec n * (1 + maxDim n m * (coefficientCap n m)^2)
def maxSteps (n m : ℕ) := maxDim n m * (maxK n m)^2+1

def solverTokens (n m : ℕ) :=
  maxSteps n m * (scanCost (maxDim n m) (maxRows n m) + stepCost (maxDim n m))

def coreWidth (b n m : ℕ) :=
  width (W b n m) (maxDim n m) (maxPrec n) (maxK n m) (maxSteps n m)

def solverWidth (b n m : ℕ) := coreWidth b n m + 2*b + maxPrec n + 8

def solverBits (b n m : ℕ) := solverTokens n m * tariff (2 * solverWidth b n m)

private lemma charge_mono {d d' r r' N N' : ℕ}
    (hd : d ≤ d') (hr : r ≤ r') (hs : N ≤ N') :
    N * (scanCost d r + stepCost d) ≤ N' * (scanCost d' r' + stepCost d') := by
  unfold scanCost stepCost
  gcongr

private lemma width_mono {b' d d' L L' K K' N N' : ℕ}
    (hb : b ≤ b') (hd : d ≤ d') (hl : L ≤ L') (hk : K ≤ K') (hs : N ≤ N') :
    width b d L K N ≤ width b' d' L' K' N' := by
  unfold width
  gcongr

private lemma limits_mono {n' m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
    maxDim n m ≤ maxDim n' m' ∧ maxRows n m ≤ maxRows n' m' ∧
    maxPrec n ≤ maxPrec n' ∧ maxK n m ≤ maxK n' m' ∧ maxSteps n m ≤ maxSteps n' m' := by
  have d : maxDim n m ≤ maxDim n' m' := by unfold maxDim;gcongr
  have l : maxPrec n ≤ maxPrec n' := by unfold maxPrec;gcongr
  have k : maxK n m ≤ maxK n' m' := by unfold maxK coefficientCap;gcongr
  exact ⟨d,by unfold maxRows;gcongr,l,k,by unfold maxSteps;gcongr⟩

theorem solverTokens_mono {n' m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
    solverTokens n m ≤ solverTokens n' m' := by
  obtain ⟨hd,hr,_,_,hs⟩ := limits_mono hn hm
  exact charge_mono hd hr hs

theorem solverWidth_mono {b' n' m' : ℕ} (hb : b ≤ b') (hn : n ≤ n') (hm : m ≤ m') :
    solverWidth b n m ≤ solverWidth b' n' m' := by
  obtain ⟨hd,_,hl,hk,hs⟩ := limits_mono hn hm
  have hw : W b n m ≤ W b' n' m' := by unfold W;gcongr
  have h : coreWidth b n m ≤ coreWidth b' n' m' := width_mono hw hd hl hk hs
  unfold solverWidth
  gcongr

theorem solverBits_mono {b' n' m' : ℕ} (hb : b ≤ b') (hn : n ≤ n') (hm : m ≤ m') :
    solverBits b n m ≤ solverBits b' n' m' := by
  have ht := solverTokens_mono hn hm
  have hw := solverWidth_mono hb hn hm
  unfold solverBits tariff
  gcongr

variable {V I : Type} [Fintype V] [Fintype I] {v t q : I → ℚ}

private lemma parameters (t : I → ℚ) (hn : Fintype.card V ≤ n) (hm : Fintype.card I ≤ m) :
    Fintype.card (X V t) ≤ maxDim n m ∧ precision V ≤ maxPrec n ∧
    K V t ≤ maxK n m ∧ limit (X V t) (K V t) ≤ maxSteps n m := by
  have d := (dim_bound V t).trans (limits_mono hn hm).1
  have l : precision V ≤ maxPrec n := (limits_mono hn hm).2.2.1
  have k : K V t ≤ maxK n m := by unfold K maxK coefficientCap;gcongr
  exact ⟨d,l,k,by unfold limit maxSteps;gcongr⟩

private lemma state_width (b : ℕ) (t : I → ℚ)
    (hn : Fintype.card V ≤ n) (hm : Fintype.card I ≤ m) :
    width (W b (Fintype.card V) (Fintype.card I)) (Fintype.card (X V t))
      (precision V) (K V t) (limit (X V t) (K V t)) ≤ coreWidth b n m := by
  obtain ⟨hd,hl,hk,hs⟩ := parameters t hn hm
  exact width_mono (by unfold W;gcongr) hd hl hk hs

variable [DecidableEq V] [DecidableEq I] {A : I → Finset V} {vs : List V} {js : List I}

theorem solver_cost (hn : Fintype.card V ≤ n) (hm : Fintype.card I ≤ m)
    (hvs : vs.length ≤ n) (hjs : js.length ≤ m)
    (hv : ∀ i, Coin.Small b (v i)) (ht : ∀ i, Coin.Small b (t i))
    (hq : ∀ i, Coin.Small b (q i)) :
    let R := facets vs js A v t q
    let N := limit (X V t) (K V t)
    let w := width (W b (Fintype.card V) (Fintype.card I)) (Fintype.card (X V t))
      (precision V) (K V t) N
    let c := charge R (precision V) (K V t) N (fun _ => 0)
    c ≤ solverTokens n m ∧ w ≤ solverWidth b n m ∧
    c * tariff (2*w) ≤ solverBits b n m ∧
    SafeRun w R (precision V) (K V t) N (fun _ => 0) := by
  have hi := facets_bits (vs:=vs) (js:=js) (A:=A) hv ht hq
  obtain ⟨hd,_,_,hs⟩ := parameters t hn hm
  have hr := (rows_bound vs js A v t q).trans (limits_mono hvs hjs).2.1
  have hw := (state_width b t hn hm).trans (show coreWidth b n m ≤ solverWidth b n m by
    unfold solverWidth;omega)
  have hh := charge_mono hd hr hs
  obtain ⟨safe,bt⟩ := bit_bound hi (precision V) (K V t)
  refine ⟨(charge_le _ _).trans hh,hw,bt.trans ?_,safe⟩
  exact Nat.mul_le_mul hh (by unfold tariff;gcongr;exact hw)

theorem solver_outputs (hn : Fintype.card V ≤ n) (hm : Fintype.card I ≤ m)
    (hv : ∀ i, Coin.Small b (v i)) (ht : ∀ i, Coin.Small b (t i))
    (hq : ∀ i, Coin.Small b (q i)) :
    let x := compute vs js A v t q
    (∀ s i, Coin.Small (solverWidth b n m) (deltaOut x s i)) ∧
    ∀ j i, Coin.Small (solverWidth b n m) (yOut A x j i) := by
  let x := compute vs js A v t q
  have hi := facets_bits (vs:=vs) (js:=js) (A:=A) hv ht hq
  have hw := state_width b t hn hm
  have hx (i) : Coin.Small (coreWidth b n m) (x i) := by
    refine ((width_bound hi (precision V) (K V t)).2 i).mono (le_trans ?_ hw)
    unfold width
    omega
  have hl := (parameters t hn hm).2.1
  have inv := (invNat_small (precision V)).mono hl
  constructor
  · intro s i
    rw [deltaOut]
    split
    · rename_i h
      have hb : Coin.Small b s := by
        obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
        rw [← e]
        exact ht _
      rw [max_comm]
      exact (((hb.mul (hx (.inl (⟨s,h⟩,i)))).sub (inv.mul hb)).nonneg).mono
        (by unfold solverWidth;omega)
    · exact small0
  · intro j i
    have hy : Coin.Small (coreWidth b n m) (Y A x j i) := by
      unfold Y
      split
      · exact hx _
      · exact small0
    have two : Coin.Small 1 2 := by unfold Coin.Small;decide
    rw [yOut,max_comm]
    exact ((((ht j).mul hy).sub (two.mul (inv.mul (ht j)))).nonneg).mono
      (by unfold solverWidth;omega)
end Cube.Fit.Norm

