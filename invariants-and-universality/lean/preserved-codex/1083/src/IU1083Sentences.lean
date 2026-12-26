import IU1083Client

/-! Concrete closed, pair-free membership formulas for each finite scheme list.
The variables of the requested instance are kept apart from its parameters.
The closing quantifiers bind exactly those parameters. -/
noncomputable section
namespace IU1083.FO.Sentences
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet
variable {n : ℕ} {M : Z}

def liftVar (ρ : Fin n → ℕ) : Fin (n+1) → ℕ :=
  Fin.cons 0 (fun i => ρ i + 1)

def translate : {k : ℕ} → Form k → (Fin k → ℕ) → Formula
  | _, .mem i j, ρ => .mem (.var (ρ i)) (.var (ρ j))
  | _, .eq i j, ρ => .eq (.var (ρ i)) (.var (ρ j))
  | _, .conj a b, ρ => .conj (translate a ρ) (translate b ρ)
  | _, .neg a, ρ => .neg (translate a ρ)
  | _, .ex a, ρ => .ex (translate a (liftVar ρ))

theorem translate_ok (a : Form n) (ρ : Fin n → ℕ) (m : ℕ) (h : ∀ i, ρ i < m) :
    (translate a ρ).Scoped m ∧ (translate a ρ).Pure := by
  induction a generalizing m with
  | mem i j | eq i j => simp [translate,Formula.Scoped,Term.Scoped,Formula.Pure,Term.Pure,h]
  | conj a b ha hb =>
    simp [translate,Formula.Scoped,Formula.Pure,(ha ρ m h).1,(ha ρ m h).2,
      (hb ρ m h).1,(hb ρ m h).2]
  | neg a ih => exact ih ρ m h
  | ex a ih =>
    apply ih (liftVar ρ) (m+1)
    intro i
    cases i using Fin.cases with
    | zero => exact Nat.zero_lt_succ _
    | succ j => simpa [liftVar] using h j

theorem translate_agrees (a : Form n) (ρ : Fin n → ℕ) (e : Env n) (he : In M e)
    (v : List Z) (h : ∀ i, v[ρ i]? = some (e i)) :
    (translate a ρ).Realize M v ↔ sat M a e := by
  induction a generalizing v with
  | mem i j | eq i j =>
    simp only [translate,Formula.Realize,Term.Denotes,h,Option.some.injEq,sat]
    constructor
    · rintro ⟨_,_,_,_,rfl,rfl,k⟩
      exact k
    · exact fun k => ⟨_,he i,_,he j,rfl,rfl,k⟩
  | conj a b ha hb => exact and_congr (ha ρ e he v h) (hb ρ e he v h)
  | neg a ih => exact not_congr (ih ρ e he v h)
  | ex a ih =>
    rw [translate,Formula.Realize,sat]
    refine exists_congr fun x => and_congr_right fun hx => ih (liftVar ρ) _ (he.push hx) _ ?_
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simpa [liftVar] using h j

def close : ℕ → Formula → Formula
  | 0, a => a
  | k+1, a => .all (close k a)

theorem close_ok (n : ℕ) (a : Formula) (m : ℕ) (h : a.Scoped (n+m)) (k : a.Pure) :
    (close n a).Scoped m ∧ (close n a).Pure := by
  induction n generalizing m with
  | zero => exact ⟨by simpa [close] using h,k⟩
  | succ n ih => exact ih (m+1) (by rwa [← Nat.add_assoc, Nat.add_right_comm])

theorem close_agrees (n : ℕ) (a : Formula) (v : List Z) :
    (close n a).Realize M v ↔ ∀ e : Env n, In M e → a.Realize M (List.ofFn e ++ v) := by
  induction n generalizing v with
  | zero =>
    simp only [close,List.ofFn_zero,List.nil_append]
    exact ⟨fun h _ _ => h,fun h => h Fin.elim0 (fun i => i.elim0)⟩
  | succ n ih =>
    simp only [close,Formula.Realize,ih]
    constructor
    · intro h e he
      rw [List.ofFn_succ' e,List.concat_eq_append,List.append_assoc,List.singleton_append]
      exact h _ (he _) _ (fun i => he i.castSucc)
    · intro h x hx e he
      have hm : In M (Fin.snoc e x : Env (n+1)) := by
        intro i
        cases i using Fin.lastCases with
        | last => simpa using hx
        | cast i => simpa using he i
      simpa only [List.ofFn_succ' (Fin.snoc e x : Env (n+1)),Fin.snoc_castSucc,
        Fin.snoc_last,List.concat_eq_append,List.append_assoc,List.singleton_append] using h _ hm

def skipTwo (i : Fin n) := i.val + 2

def sepBody (a : Form (n+1)) : Formula :=
  .all (.ex (.all (.iff (.mem (.var 0) (.var 1))
    (.conj (.mem (.var 0) (.var 2)) (translate a (liftVar skipTwo))))))

def collBody (a : Form (n+2)) : Formula :=
  let r := translate a (liftVar (liftVar skipTwo))
  .all (.ex (.all (.imp (.mem (.var 0) (.var 2))
    (.imp (.ex r) (.ex (.conj (.mem (.var 0) (.var 2)) r))))))

def sentence : Instance → Formula
  | .sep (n := n) a => close n (sepBody a)
  | .coll (n := n) a => close n (collBody a)

theorem lift_ok {ρ : Fin n → ℕ} {k : ℕ} (h : ∀ i, ρ i < k) :
    ∀ i, liftVar ρ i < k+1 := by
  intro i
  cases i using Fin.cases with
  | zero => exact Nat.zero_lt_succ _
  | succ j => simpa [liftVar] using h j

theorem sentence_ok (s : Instance) : (sentence s).Scoped 0 ∧ (sentence s).Pure := by
  cases s with
  | @sep n a =>
    obtain ⟨h,k⟩ := translate_ok a (liftVar skipTwo) (n+3)
      (lift_ok (fun i => Nat.add_lt_add_right i.isLt 2))
    apply close_ok <;> simp [sepBody,Formula.Scoped,Formula.Pure,Term.Scoped,Term.Pure,h,k]
  | @coll n a =>
    obtain ⟨h,k⟩ := translate_ok a (liftVar (liftVar skipTwo)) (n+4)
      (lift_ok (lift_ok (fun i => Nat.add_lt_add_right i.isLt 2)))
    apply close_ok <;> simp [collBody,Formula.Scoped,Formula.Pure,Term.Scoped,Term.Pure,h,k]

theorem lookup (e : Env n) (z y x : Z) :
    ∀ i, (z :: y :: x :: List.ofFn e)[liftVar skipTwo i]? = some ((Fin.cons z e : Env _) i) := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => simp [liftVar,skipTwo]

theorem lookup₂ (e : Env n) (w z y x : Z) :
    ∀ i, (w :: z :: y :: x :: List.ofFn e)[liftVar (liftVar skipTwo) i]? =
      some ((Fin.cons w (Fin.cons z e : Env _) : Env _) i) := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => simpa [liftVar] using lookup e z y x j

theorem varMem {v : List Z} {i j : ℕ} {x y : Z} (hx : x ∈ M) (hy : y ∈ M)
    (a : v[i]? = some x) (b : v[j]? = some y) :
    (Formula.mem (.var i) (.var j)).Realize M v ↔ x ∈ y := by
  simp only [Formula.Realize,Term.Denotes,a,b,Option.some.injEq]
  exact ⟨fun ⟨_,_,_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,hx,_,hy,rfl,rfl,h⟩⟩

theorem sentence_agrees (t : M.IsTransitive) (s : Instance) :
    (sentence s).Realize M [] ↔ holds M s := by
  cases s with
  | @sep n a =>
    rw [sentence,close_agrees,holds]
    refine forall_congr' fun e => imp_congr_ctx Iff.rfl fun he => ?_
    rw [List.append_nil,sepBody,Formula.Realize]
    refine forall_congr' fun x => imp_congr_ctx Iff.rfl fun hx => ?_
    rw [Formula.Realize]
    have eq (y : Z) (hy : y ∈ M) :
        (∀ z ∈ M, (Formula.iff (.mem (.var 0) (.var 1))
          (.conj (.mem (.var 0) (.var 2)) (translate a (liftVar skipTwo)))).Realize M
            (z :: y :: x :: List.ofFn e)) ↔
        y = x.sep (fun z => sat M a (Fin.cons z e)) := by
      have k (z : Z) (hz : z ∈ M) := translate_agrees a _ _ (he.push hz) _ (lookup e z y x)
      constructor
      · intro h
        apply ZFSet.ext
        intro z
        rw [mem_sep]
        by_cases hz : z ∈ M
        · have r := h z hz
          rwa [Formula.Realize,varMem hz hy rfl rfl,Formula.Realize,varMem hz hx rfl rfl,k z hz] at r
        · exact iff_of_false (fun p => hz (t.mem_trans p hy)) (fun p => hz (t.mem_trans p.1 hx))
      · intro h z hz
        rw [Formula.Realize,varMem hz hy rfl rfl,Formula.Realize,varMem hz hx rfl rfl,k z hz]
        exact (congrArg (z ∈ ·) h).to_iff.trans mem_sep
    exact ⟨fun ⟨y,hy,k⟩ => (eq y hy).mp k ▸ hy,fun h => ⟨_,h,(eq _ h).mpr rfl⟩⟩
  | @coll n a =>
    rw [sentence,close_agrees,holds]
    refine forall_congr' fun e => imp_congr_ctx Iff.rfl fun he => ?_
    rw [List.append_nil,collBody,Formula.Realize]
    refine forall_congr' fun x => imp_congr_ctx Iff.rfl fun hx => ?_
    rw [Formula.Realize]
    refine exists_congr fun y => and_congr_right fun hy => ?_
    rw [Formula.Realize]
    constructor
    · intro h z hz
      have hm := t.mem_trans hz hx
      have k := h z hm
      rw [Formula.Realize,varMem hm hx rfl rfl] at k
      specialize k hz
      rw [Formula.Realize,Formula.Realize,Formula.Realize] at k
      rintro ⟨w,hw,hw'⟩
      obtain ⟨v,hv,hv'⟩ := k ⟨w,hw,(translate_agrees a _ _ ((he.push hm).push hw) _
        (lookup₂ e w z y x)).mpr hw'⟩
      rw [Formula.Realize,varMem hv hy rfl rfl,translate_agrees a _ _ ((he.push hm).push hv) _
        (lookup₂ e v z y x)] at hv'
      exact ⟨_,hv'⟩
    · intro h z hm
      rw [Formula.Realize,varMem hm hx rfl rfl]
      intro hz
      rw [Formula.Realize,Formula.Realize,Formula.Realize]
      rintro ⟨w,hw,hw'⟩
      obtain ⟨v,hv,hv'⟩ := h z hz ⟨w,hw,(translate_agrees a _ _ ((he.push hm).push hw) _
        (lookup₂ e w z y x)).mp hw'⟩
      have hvM := t.mem_trans hv hy
      refine ⟨v,hvM,?_⟩
      rw [Formula.Realize,varMem hvM hy rfl rfl,translate_agrees a _ _ ((he.push hm).push hvM) _
        (lookup₂ e v z y x)]
      exact ⟨hv,hv'⟩

end IU1083.FO.Sentences
