import IUPrintedDegreeLaws855Fused

open Set Function Part
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.SmoothFiber9416

theorem nativeRecursiveIn_pointwise_eq {O : Set (ℕ → Part ℕ)} {f g : ℕ → Part ℕ}
    (hf : Nat.RecursiveIn O f) (h : ∀ i, f i = g i) : Nat.RecursiveIn O g :=
  (funext h : f = g) ▸ hf

/-- The prefix is stored in reverse order. Zero is the empty prefix and
a successor carries one tagged Bool and the exact preceding prefix. -/
def pushHistoryCode (p b : ℕ) : ℕ := (Nat.pair p b).succ

def reversedHistoryCode : List Bool → ℕ
  | [] => 0
  | b :: l => pushHistoryCode (reversedHistoryCode l) b.toNat

theorem reversedHistoryCode_injective : Injective reversedHistoryCode := by
  intro u
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons b l =>
      change 0 = (Nat.pair (reversedHistoryCode l) b.toNat).succ at h
      exact (Nat.succ_ne_zero _ h.symm).elim
  | cons b l ih =>
    intro v h
    cases v with
    | nil =>
      change (Nat.pair (reversedHistoryCode l) b.toNat).succ = 0 at h
      exact (Nat.succ_ne_zero _ h).elim
    | cons c k =>
      have he : Nat.pair (reversedHistoryCode l) b.toNat = Nat.pair (reversedHistoryCode k) c.toNat :=
        Nat.succ.inj h
      have he' := congrArg Nat.unpair he
      simp only [Nat.unpair_pair] at he'
      have hk := ih (congrArg Prod.fst he')
      have hb : b = c := by
        have hf := congrArg Prod.snd he'
        cases b <;> cases c <;> simp_all
      exact congrArg₂ List.cons hb hk

/-- No restriction of the strategy class is introduced by using a real
as the history-address table. Defaults are off the legal code range. -/
theorem every_history_strategy_has_tape (s : List Bool → Bool) :
    ∃ t : Cantor, ∀ l, t (reversedHistoryCode l) = s l := by
  classical
  let t (n : ℕ) : Bool := if h : ∃ l, reversedHistoryCode l = n then s (Classical.choose h) else false
  refine ⟨t, fun l => ?_⟩
  let h : ∃ k, reversedHistoryCode k = reversedHistoryCode l := ⟨l, rfl⟩
  have hk := reversedHistoryCode_injective (Classical.choose_spec h)
  change (if q : ∃ k, reversedHistoryCode k = reversedHistoryCode l
     then s (Classical.choose q) else false) = s l
  rw [dite_eq_left h, hk]

/-- A register holds (round number, exact coded past). The distinction
between the I/II choices is kept in the order of actual pushes. -/
def coneGameRound (first : Bool) (s c : Cantor) (q : ℕ) : ℕ :=
  let i := q.unpair.1
  let p := q.unpair.2
  let b := (c i).toNat
  let next := if first then pushHistoryCode (pushHistoryCode p (s p).toNat) b
    else let p' := pushHistoryCode p b
         pushHistoryCode p' (s p').toNat
  Nat.pair i.succ next

def coneGameState (first : Bool) (s c : Cantor) (i : ℕ) : ℕ :=
  ((coneGameRound first s c)^[i]) (Nat.pair 0 0)

def coneGameReply (first : Bool) (s c : Cantor) (i : ℕ) : Bool :=
  let p := (coneGameState first s c i).unpair.2
  if first then s p else s (pushHistoryCode p (c i).toNat)

theorem coneGameState_succ (first : Bool) (s c : Cantor) (i : ℕ) :
    coneGameState first s c (i+1) = coneGameRound first s c (coneGameState first s c i) := by
  simp only [coneGameState, Function.iterate_succ_apply']

/-- Exactly the past at each round boundary. At a second-player turn
the first player's current move is also appended before the lookup. -/
def coneGamePlayedHistory (first : Bool) (s c : Cantor) : ℕ → List Bool
  | 0 => []
  | i+1 =>
    let past := coneGamePlayedHistory first s c i
    if first then c i :: coneGameReply first s c i :: past
    else coneGameReply first s c i :: c i :: past

theorem coneGameState_is_historyCode (first : Bool) (s c : Cantor) (i : ℕ) :
    coneGameState first s c i = Nat.pair i (reversedHistoryCode (coneGamePlayedHistory first s c i)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [coneGameState_succ, ih]
    cases first <;> simp [coneGameRound, coneGamePlayedHistory, coneGameReply, reversedHistoryCode, ih]

theorem coneGameReply_is_history_strategy (first : Bool) (s c : Cantor) (i : ℕ) :
    coneGameReply first s c i =
      s (reversedHistoryCode (if first then coneGamePlayedHistory first s c i
        else c i :: coneGamePlayedHistory first s c i)) := by
  cases first <;> simp [coneGameReply, coneGameState_is_historyCode, reversedHistoryCode]

private theorem native_pushHistoryCode {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n => pushHistoryCode (f n) (g n)) :=
  ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.succ (ActualTotalRecursiveIn.pair hf hg)

theorem coneGameRound_native {O : Set (ℕ →. ℕ)} (first : Bool) (s c : Cantor)
    (hs : ActualTotalRecursiveIn O (fun n => (s n).toNat))
    (hc : ActualTotalRecursiveIn O (fun n => (c n).toNat)) :
    ActualTotalRecursiveIn O (coneGameRound first s c) := by
  let i : ℕ → ℕ := fun q => q.unpair.1
  let p : ℕ → ℕ := fun q => q.unpair.2
  have hi : ActualTotalRecursiveIn O i := ActualTotalRecursiveIn.left
  have hp : ActualTotalRecursiveIn O p := ActualTotalRecursiveIn.right
  have hI := ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.succ hi
  cases first with
  | false =>
    have h1 := native_pushHistoryCode hp (ActualTotalRecursiveIn.comp hc hi)
    exact ActualTotalRecursiveIn.pair hI
      (native_pushHistoryCode h1 (ActualTotalRecursiveIn.comp hs h1))
  | true =>
    have h1 := native_pushHistoryCode hp (ActualTotalRecursiveIn.comp hs hp)
    exact ActualTotalRecursiveIn.pair hI
      (native_pushHistoryCode h1 (ActualTotalRecursiveIn.comp hc hi))

/-- All legal replies are computed with the actual opponent's tape
as the sole oracle once that tape computes the fixed strategy. -/
theorem coneGameReply_native (first : Bool) (s c : Cantor) (hs : physicalTapeReducesTo s c) :
    physicalTapeReducesTo (coneGameReply first s c) c := by
  let O : Set (ℕ →. ℕ) := {physicalTapeOracle c}
  have hs' : ActualTotalRecursiveIn O (fun n => (s n).toNat) := hs
  have hc : ActualTotalRecursiveIn O (fun n => (c n).toNat) := Nat.RecursiveIn.oracle _ rfl
  have hStep := coneGameRound_native first s c hs' hc
  have hClock : ActualTotalRecursiveIn O (fun n => Nat.pair (Nat.pair 0 0) n) :=
    ActualTotalRecursiveIn.pair (ActualTotalRecursiveIn.const (Nat.pair 0 0)) ActualTotalRecursiveIn.id
  have hQ : ActualTotalRecursiveIn O (coneGameState first s c) := by
    apply nativeRecursiveIn_pointwise_eq
      (ActualTotalRecursiveIn.comp (recursiveIn_iterated_step hStep) hClock)
    intro i
    simp only [Function.comp_apply, Nat.unpair_pair, coneGameState]
  have hPast := ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.right hQ
  cases first with
  | false => exact ActualTotalRecursiveIn.comp hs' (native_pushHistoryCode hPast hc)
  | true => exact ActualTotalRecursiveIn.comp hs' hPast

theorem physicalInterleaveTape_measurable_for_game :
    Measurable (fun w : Cantor × Cantor => physicalInterleaveTape w.1 w.2) := by
  apply measurable_pi_iff.mpr
  intro n
  by_cases h : n % 2 = 0
  · simpa only [physicalInterleaveTape, h, ↓reduceIte, Function.comp_def] using
      (measurable_pi_apply (n/2)).comp (measurable_fst : Measurable (Prod.fst : Cantor × Cantor → Cantor))
  · simpa only [physicalInterleaveTape, h, ↓reduceIte, Function.comp_def] using
      (measurable_pi_apply (n/2)).comp (measurable_snd : Measurable (Prod.snd : Cantor × Cantor → Cantor))

/-- The precise remaining game-theoretic premise, restricted to Borel
payoffs for alternating binary moves. Not full AD, and not the cone
dichotomy as a hypothesis. -/
def BorelBinaryDeterminacy : Prop :=
  ∀ W : Set (Cantor × Cantor), MeasurableSet W →
    (∃ s : Cantor, ∀ c : Cantor, (coneGameReply true s c, c) ∈ W) ∨
    (∃ s : Cantor, ∀ c : Cantor, (c, coneGameReply false s c) ∉ W)

/-- Martin's fixed-strategy degree argument with the original alternating
physical join. The payoff is Borel and code transport is literal. -/
theorem native_borel_cone_dichotomy_of_borel_binary_determinacy
    (det : BorelBinaryDeterminacy)
    (U : Set Cantor) (mU : MeasurableSet U)
    (hInv : ∀ x y, actualTapeDegreeSame x y → (x ∈ U ↔ y ∈ U)) :
    (∃ s : Cantor, ∀ c, physicalTapeReducesTo s c → c ∈ U) ∨
    (∃ s : Cantor, ∀ c, physicalTapeReducesTo s c → c ∉ U) := by
  let W : Set (Cantor × Cantor) := (fun w => physicalInterleaveTape w.1 w.2) ⁻¹' U
  have mW : MeasurableSet W := physicalInterleaveTape_measurable_for_game mU
  rcases det W mW with ⟨s, hs⟩ | ⟨s, hs⟩
  · refine Or.inl ⟨s, fun c hc => ?_⟩
    let x := coneGameReply true s c
    have hxc := coneGameReply_native true s c hc
    have hr : physicalTapeReducesTo c c := Nat.RecursiveIn.oracle _ rfl
    exact (hInv (physicalInterleaveTape x c) c
      ⟨physicalInterleaveTape_least hxc hr, physicalInterleaveTape_right_reduces x c⟩).mp (hs c)
  · refine Or.inr ⟨s, fun c hc hu => ?_⟩
    let x := coneGameReply false s c
    have hxc := coneGameReply_native false s c hc
    have hr : physicalTapeReducesTo c c := Nat.RecursiveIn.oracle _ rfl
    exact hs c ((hInv (physicalInterleaveTape c x) c
      ⟨physicalInterleaveTape_least hr hxc, physicalInterleaveTape_left_reduces c x⟩).mpr hu)

end InvariantsUniversality.SmoothFiber9416

#print axioms InvariantsUniversality.SmoothFiber9416.reversedHistoryCode_injective
#print axioms InvariantsUniversality.SmoothFiber9416.every_history_strategy_has_tape
#print axioms InvariantsUniversality.SmoothFiber9416.coneGameState_is_historyCode
#print axioms InvariantsUniversality.SmoothFiber9416.coneGameReply_is_history_strategy
#print axioms InvariantsUniversality.SmoothFiber9416.coneGameReply_native
#print axioms InvariantsUniversality.SmoothFiber9416.native_borel_cone_dichotomy_of_borel_binary_determinacy
