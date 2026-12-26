import IU923FreePR

/-!
Natural-number quantification for projected prefix tests. The uniform
input is the coordinatewise pairing of a real with the constant natural.
-/

namespace IU923

theorem pre_congr {x y : B} {n : ℕ} (h : ∀ i < n, x i = y i) : pre x n = pre y n :=
  congrArg Encodable.encode (congrArg List.ofFn (funext fun i : Fin n => h i i.isLt))

namespace PR

/-- On ((prefix, j), n), pair each of the first n entries with j. -/
def addNatPrefix : PR :=
  tabulate (.pair (.comp nth (.pair (.comp .fst .fst) .snd)) (.comp .snd .fst))

theorem run_addNatPrefix (x : B) (m j n : ℕ) (h : n ≤ m) :
    run addNatPrefix (Nat.pair (Nat.pair (pre x m) j) n) =
      pre (pairB x (fun _ => j)) n := by
  rw [addNatPrefix, run_tabulate]
  exact pre_congr fun i hi => by simp [pairB, hi.trans_le h]

/-- On ((prefix, j), n), recover the first n entries of witness j. -/
def witnessRowPrefix : PR :=
  tabulate (.comp nth (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)))

theorem run_witnessRowPrefix (w : B) (m j n : ℕ)
    (h : ∀ i < n, Nat.pair j i < m) :
    run witnessRowPrefix (Nat.pair (Nat.pair (pre w m) j) n) =
      pre (fun i => w (Nat.pair j i)) n := by
  rw [witnessRowPrefix, run_tabulate]
  exact pre_congr fun i hi => by simp [h i hi]

/-- At stage pair(j,n)+1 run the original test on the length n
prefixes of the input tagged j and witness row j. Stage zero accepts. -/
def allNat (t : PR) : PR :=
  let m : PR := .comp length .snd
  let p : PR := .comp pred m
  let j : PR := .comp .fst p
  let n : PR := .comp .snd p
  ifZero m .zero (.comp t (.pair
    (.comp addNatPrefix (.pair (.pair .fst j) n))
    (.comp witnessRowPrefix (.pair (.pair .snd j) n))))

theorem run_allNat_zero (t : PR) (x w : B) :
    run (allNat t) (Nat.pair (pre x 0) (pre w 0)) = 0 := by
  simp [allNat]

theorem run_allNat_succ (t : PR) (x w : B) (j n : ℕ) :
    run (allNat t) (Nat.pair (pre x (Nat.pair j n + 1)) (pre w (Nat.pair j n + 1))) =
      run t (Nat.pair (pre (pairB x (fun _ => j)) n) (pre (fun i => w (Nat.pair j i)) n)) := by
  have hn := (Nat.right_le_pair j n).trans (Nat.le_succ _)
  have hi (i : ℕ) (h : i < n) : Nat.pair j i < Nat.pair j n + 1 :=
    (Nat.pair_lt_pair_right j h).trans (Nat.lt_succ_self _)
  simp [allNat, run_addNatPrefix x _ j n hn, run_witnessRowPrefix w _ j n hi]

theorem run_hd_pre_succ (w : B) (n : ℕ) : run hd (pre w (n+1)) = w 0 := by
  rw [pre, run_hd, List.ofFn_succ]
  rfl

theorem run_tl_pre_succ (w : B) (n : ℕ) :
    run tl (pre w (n+1)) = pre (fun i => w (i+1)) n := by
  rw [pre, run_tl, List.ofFn_succ]
  rfl

/-- The first witness entry is the chosen natural. At stage n+1 the
remaining entries supply exactly n witness values for the original test. -/
def someNat (t : PR) : PR :=
  let m : PR := .comp length .snd
  let j : PR := .comp hd .snd
  let n : PR := .comp pred m
  ifZero m .zero (.comp t (.pair
    (.comp addNatPrefix (.pair (.pair .fst j) n))
    (.comp tl .snd)))

theorem run_someNat_zero (t : PR) (x w : B) :
    run (someNat t) (Nat.pair (pre x 0) (pre w 0)) = 0 := by
  simp [someNat]

theorem run_someNat_succ (t : PR) (x w : B) (n : ℕ) :
    run (someNat t) (Nat.pair (pre x (n+1)) (pre w (n+1))) =
      run t (Nat.pair (pre (pairB x (fun _ => w 0)) n) (pre (fun i => w (i+1)) n)) := by
  simp [someNat, run_hd_pre_succ, run_tl_pre_succ, run_addNatPrefix x _ _ n (Nat.le_succ _)]

end PR

variable {A : Type} {c : A → B} {P : A × ℕ → Prop}

theorem proj.forall_nat
    (h : proj (fun p : A × ℕ => pairB (c p.1) (fun _ => p.2)) P) :
    proj c (fun a => ∀ j, P (a, j)) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨.allNat t, fun a => ?_⟩
  constructor
  · intro ha
    choose v hv using fun j => (ht (a, j)).mp (ha j)
    refine ⟨fun k => v k.unpair.1 k.unpair.2, fun m => ?_⟩
    cases m with
    | zero => exact PR.run_allNat_zero _ _ _
    | succ m =>
      rw [← Nat.pair_unpair m, PR.run_allNat_succ]
      simp only [Nat.unpair_pair]
      exact hv m.unpair.1 m.unpair.2
  · rintro ⟨w, hw⟩ j
    apply (ht (a, j)).mpr
    refine ⟨fun i => w (Nat.pair j i), fun n => ?_⟩
    exact (PR.run_allNat_succ t (c a) w j n).symm.trans (hw _)

theorem proj.exists_nat
    (h : proj (fun p : A × ℕ => pairB (c p.1) (fun _ => p.2)) P) :
    proj c (fun a => ∃ j, P (a, j)) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨.someNat t, fun a => ?_⟩
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨v, hv⟩ := (ht (a, j)).mp hj
    let w : B := fun k => Nat.casesOn k j v
    refine ⟨w, fun m => ?_⟩
    cases m with
    | zero => exact PR.run_someNat_zero _ _ _
    | succ m =>
      rw [PR.run_someNat_succ]
      exact hv m
  · rintro ⟨w, hw⟩
    refine ⟨w 0, (ht (a, w 0)).mpr ⟨fun i => w (i+1), fun n => ?_⟩⟩
    exact (PR.run_someNat_succ t (c a) w n).symm.trans (hw _)

theorem light.forall_nat
    (h : light (fun p : A × ℕ => pairB (c p.1) (fun _ => p.2)) P) :
    light c (fun a => ∀ j, P (a, j)) :=
  ⟨h.1.forall_nat, h.2.exists_nat.congr (fun _ => not_forall.symm)⟩

theorem light.exists_nat
    (h : light (fun p : A × ℕ => pairB (c p.1) (fun _ => p.2)) P) :
    light c (fun a => ∃ j, P (a, j)) :=
  ⟨h.1.exists_nat, h.2.forall_nat.congr (fun _ => not_exists.symm)⟩

end IU923
