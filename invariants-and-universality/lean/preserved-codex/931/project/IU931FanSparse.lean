import IU931FanLocal

/-! Select sparse levels of the original fan, leaving the alphabets and
the distinguished splits unchanged. Each intervening interval forces
one more open test simultaneously for all earlier choices. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set Function

variable {a : ℕ → ℕ} {s : ℕ → Fan a}

private theorem fan_cutoff (α : Fan a) {U : Set (Fan a)} (op : IsOpen U)
    (p : ℕ) (hit : ∀ b : WordAt a p, writeFan b α ∈ U) :
    ∃ M : ℕ, ∀ x : Fan a, (∀ j, p ≤ j → j < M → x j = α j) → x ∈ U := by
  choose N sub using fun b => fan_cyl op (hit b)
  obtain ⟨M,hM⟩ := Finite.bddAbove_range N
  refine ⟨M,fun x h => sub (readFan p x) x ?_⟩
  intro j hj
  by_cases e : j < p
  · simp [writeFan,readFan,e]
  · rw [writeFan,dite_eq_right e]
    exact h j (le_of_not_gt e) (hj.trans_le (hM (mem_range_self _)))

private theorem fan_embedding (α : Fan a) (t : ℕ → ℕ) (ht : StrictMono t) :
    ∃ P : Fan (a ∘ t) → Fan a, Continuous P ∧ (∀ x n, P x (t n) = x n) ∧
      ∀ x j, j ∉ range t → P x j = α j := by
  classical
  let P (x : Fan (a ∘ t)) (j : ℕ) : Fin (a j+2) :=
    if h : j ∈ range t then Fin.cast (congrArg (fun k => a k+2) h.choose_spec : a (t h.choose)+2 = a j+2)
      (x h.choose) else α j
  refine ⟨P,continuous_pi fun j => ?_,?_,fun _ _ h => dite_eq_right h⟩
  · by_cases h : j ∈ range t
    · simp only [P,dite_eq_left h]
      have hv : Continuous (fun x : Fan (a ∘ t) => x h.choose) := continuous_apply _
      exact (show Continuous (Fin.cast (congrArg (fun k => a k+2) h.choose_spec : a (t h.choose)+2 = a j+2)) from continuous_of_discreteTopology).comp hv
    · simp only [P,dite_eq_right h]
      exact continuous_const
  · intro x n
    have h : t n ∈ range t := mem_range_self n
    apply Fin.ext
    simp only [P,dite_eq_left h,Fin.val_cast]
    exact congrArg (fun i => (x i).val) (ht.injective h.choose_spec)

theorem fan_sparse (α : Fan a) (U : ℕ → Set (Fan a)) (L : ℕ → ℕ → ℕ)
    (op : ∀ n, IsOpen (U n)) (hit : ∀ p (b : WordAt a p) n, writeFan b α ∈ U n)
    (late : ∀ l, ∃ n ≥ l, ∀ j < n, s n j = α j) :
    ∃ (t : ℕ → ℕ) (P : Fan (a ∘ t) → Fan a) (ρ : Fan (a ∘ t)),
      StrictMono t ∧ Continuous P ∧
      (∀ n (x y : Fan (a ∘ t)), (∀ j ≥ n, x j = y j) → ∀ j ≥ t n, P x j = P y j) ∧
      (∀ n (x : Fan (a ∘ t)), (∀ j < n, x j = ρ j) → ∀ i,
        P (update x n i) = forkAt s (t n) i (P x)) ∧
      ∀ n (b c d e : Fan (a ∘ t)), (∀ j < n, b j = c j) → (∀ j < n, d j = e j) →
        (∀ j ≥ n, b j = d j) → (∀ j ≥ n, c j = e j) →
        ∃ (p : ℕ) (w v : WordAt a p) (x y : Fan a), x ∈ ⋂ i, U i ∧ y ∈ ⋂ i, U i ∧
          (∀ j < L p n, x j = α j) ∧ (∀ j < L p n, y j = α j) ∧
          P b = writeFan w x ∧ P d = writeFan v x ∧
          P c = writeFan w y ∧ P e = writeFan v y := by
  classical
  choose B bound using fun p n => fan_cutoff α (op n) p (fun b => hit p b n)
  choose T big agree using fun p n => late (max p (max (B p n) (L p n)))
  let p : ℕ → ℕ := Nat.rec 0 fun n r => T r n + 1
  let t (n : ℕ) := T (p n) n
  have pt (n : ℕ) : p n ≤ t n := (le_max_left _ _).trans (big _ _)
  have hp : StrictMono p := strictMono_nat_of_lt_succ fun n => Nat.lt_succ_of_le (pt n)
  have earlier {m n : ℕ} (h : m < n) : t m < p n := hp.monotone (Nat.succ_le_of_lt h)
  have ht : StrictMono t := fun _ n h => (earlier h).trans_le (pt n)
  obtain ⟨P,cont,bit,fixed⟩ := fan_embedding α t ht
  let ρ : Fan (a ∘ t) := fun n => α (t n)
  have gap (x : Fan (a ∘ t)) (i j : ℕ) (l : p i ≤ j) (h : j < t i) : P x j = α j := by
    apply fixed
    rintro ⟨m,rfl⟩
    exact (earlier (ht.lt_iff_lt.mp h)).not_ge l
  have tail (n : ℕ) (x y : Fan (a ∘ t)) (same : ∀ j ≥ n, x j = y j) :
      ∀ j ≥ t n, P x j = P y j := by
    intro j hj
    by_cases h : j ∈ range t
    · obtain ⟨m,rfl⟩ := h
      rw [bit,bit]
      exact same m (ht.le_iff_le.mp hj)
    · rw [fixed x j h,fixed y j h]
  refine ⟨t,P,ρ,ht,cont,tail,?_,?_⟩
  · intro n x hx i
    funext j
    rcases lt_trichotomy j (t n) with l | rfl | h
    · rw [forkAt,ite_eq_left l,agree (p n) n j l]
      by_cases h : j ∈ range t
      · obtain ⟨m,rfl⟩ := h
        have mn := ht.lt_iff_lt.mp l
        rw [bit,update_of_ne mn.ne,hx m mn]
      · exact fixed _ _ h
    · simp [forkAt,bit]
    · rw [forkAt,ite_eq_right h.not_gt,update_of_ne h.ne']
      by_cases e : j ∈ range t
      · obtain ⟨m,rfl⟩ := e
        rw [bit,bit,update_of_ne (ht.lt_iff_lt.mp h).ne']
      · rw [fixed _ j e,fixed _ j e]
  · intro n b c d e bc de bd ce
    let suf (x : Fan (a ∘ t)) : Fan a := fun j => if j < t n then α j else P x j
    have good (x) : suf x ∈ ⋂ i, U i := by
      refine mem_iInter.mpr fun i => bound (p i) i _ ?_
      intro j l h
      by_cases z : j < t n
      · exact ite_eq_left z
      · rw [show suf x j = P x j from ite_eq_right z]
        exact gap x i j l (h.trans_le ((le_max_left _ _).trans
          ((le_max_right _ _).trans (big _ _))))
    have left (x) : ∀ j < L (p n) n, suf x j = α j :=
      fun _ h => ite_eq_left (h.trans_le ((le_max_right _ _).trans
        ((le_max_right _ _).trans (big _ _))))
    have join (x y z : Fan (a ∘ t)) (xy : ∀ j < n, x j = y j)
        (zy : ∀ j ≥ n, z j = y j) : P y = writeFan (readFan (p n) (P x)) (suf z) := by
      funext j
      rcases (lt_or_ge j (p n)) with h|h
      · rw [writeFan,dite_eq_left h]
        change P y j = P x j
        by_cases r : j ∈ range t
        · obtain ⟨m,rfl⟩ := r
          rw [bit,bit]
          exact (xy m (ht.lt_iff_lt.mp (h.trans_le (pt n)))).symm
        · rw [fixed _ j r,fixed _ j r]
      · have h := h.not_gt
        rw [writeFan,dite_eq_right h]
        unfold suf
        split
        · exact gap _ _ _ (le_of_not_gt h) (by assumption)
        · exact (tail n z y zy j (le_of_not_gt (by assumption))).symm
    exact ⟨p n,_,_,suf b,suf c,good b,good c,left b,left c,
      join b b b (fun _ _ => rfl) (fun _ _ => rfl),join d d b (fun _ _ => rfl) bd,
      join b c c bc (fun _ _ => rfl),join d e c de ce⟩

end InvariantsUniversality.ProductsAndOrbit931
