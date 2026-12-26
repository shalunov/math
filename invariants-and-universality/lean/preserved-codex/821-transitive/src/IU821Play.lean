import IU821Arithmetic

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z}

/-- A response to an actual finite history. With side false the opponent
plays a given sequence on odd turns. With side true it plays a constant
challenge on every even turn. -/
def move (s : List ℕ → ℕ) (q : ℕ → ℕ) (i : Bool) (j : ℕ) (w : List ℕ) : ℕ :=
  if j % 2 = i.toNat then s w else q (j/2)

def run (s : List ℕ → ℕ) (q : ℕ → ℕ) (i : Bool) (j : ℕ) : ℕ :=
  move s q i j (List.ofFn fun k : Fin j => run s q i k.val)
termination_by j
decreasing_by exact k.isLt

theorem run_eq (s : List ℕ → ℕ) (q : ℕ → ℕ) (i : Bool) (j : ℕ) :
    run s q i j = move s q i j (before (run s q i) j) := by
  rw [run]; rfl

theorem run_follows (s : List ℕ → ℕ) (q : ℕ → ℕ) (i : Bool) :
    follows s i (run s q i) := by
  intro n
  rw [run_eq,move,ite_eq_left]
  cases i <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem run_against (s : List ℕ → ℕ) (q : ℕ → ℕ) (i : Bool) (n : ℕ) :
    run s q i (2*n + (!i).toNat) = q n := by
  rw [run_eq,move,ite_eq_right]
  · congr 1; cases i <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_false,Bool.toNat_true] <;> omega
  · cases i <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem list_injective : Function.Injective listCode := by
  intro u v e
  have le (a b : List ℕ) (eq : listCode a = listCode b) : a.length ≤ b.length := by
    by_contra! h
    have d := (digit_mem (w:=a) (n:=b.length) (k:=a[b.length])).mpr ⟨h,rfl⟩
    rw [eq] at d
    exact (lt_irrefl _) (digit_mem.mp d).choose
  refine List.ext_getElem (le_antisymm (le u v e) (le v u e.symm)) fun i hi hj => ?_
  have d := (digit_mem (w:=u) (n:=i) (k:=u[i])).mpr ⟨hi,rfl⟩
  rw [e] at d
  exact (digit_mem.mp d).choose_spec.symm

theorem strategy_entry (s : List ℕ → ℕ) (w : List ℕ) (b : Z) :
    pair (listCode w) b ∈ strategyCode s ↔ nat (s w) = b := by
  constructor
  · intro h
    obtain ⟨u,e⟩ := mem_range.mp h
    obtain ⟨d,f⟩ := pair_injective e
    obtain rfl := list_injective d
    exact f
  · rintro rfl
    exact mem_range.mpr ⟨w,rfl⟩

def DomainAt (t j : Z) := ∀ d ∈ numbers, d ∈ j ↔ ∃ b ∈ numbers, pair d b ∈ t

theorem domain_before (p : ℕ → ℕ) (n j : ℕ) :
    DomainAt (listCode (before p n)) (nat j) ↔ j = n := by
  constructor
  · intro h
    have r (k : ℕ) : k < j ↔ k < n := by
      rw [← nat_nat,h _ (nat_mem_numbers _)]
      constructor
      · rintro ⟨b,hb,e⟩
        obtain ⟨a,rfl⟩ := mem_range.mp hb
        exact (before_digit.mp e).1
      · exact fun l => ⟨_,nat_mem_numbers _,before_digit.mpr ⟨l,rfl⟩⟩
    have := r j
    have := r n
    omega
  · rintro rfl d hd
    obtain ⟨a,rfl⟩ := mem_range.mp hd
    rw [nat_nat]
    constructor
    · exact fun l => ⟨_,nat_mem_numbers _,before_digit.mpr ⟨l,rfl⟩⟩
    · rintro ⟨b,hb,e⟩
      obtain ⟨v,rfl⟩ := mem_range.mp hb
      exact (before_digit.mp e).1

def Respond (M S Q : Z) (i : Bool) (t j b : Z) :=
  ∃ k ∈ numbers, ∃ d ∈ M, plus M k k d ∧
    ((d = j ∧ (if i then Q = b else pair t b ∈ S)) ∨
      (suc M d j ∧ (if i then pair t b ∈ S else pair k b ∈ Q)))

def Against (i : Bool) (q : ℕ → ℕ) (Q : Z) :=
  if i then ∀ n, nat (q n) = Q else Q = playCode q

theorem respond_iff (z : ZFModel M) (s : List ℕ → ℕ)
    {i : Bool} {q : ℕ → ℕ} {Q : Z} (aq : Against i q Q)
    (w : List ℕ) (j : ℕ) (b : Z) :
    Respond M (strategyCode s) Q i (listCode w) (nat j) b ↔ nat (move s q i j w) = b := by
  have r (k : ℕ) : (nat (k+k) = nat j ∧
      (if i then Q = b else pair (listCode w) b ∈ strategyCode s)) ∨
      (suc M (nat (k+k)) (nat j) ∧
        (if i then pair (listCode w) b ∈ strategyCode s else pair (nat k) b ∈ Q)) ↔
      ((k+k = j ∨ k+k+1 = j) ∧ nat (move s q i j w) = b) := by
    rw [suc_iff z (z.nat_mem _) (z.nat_mem _),← nat_suc,nat_injective.eq_iff,
      nat_injective.eq_iff]
    by_cases h : k+k = j
    · subst j
      cases i <;> simp [move,show (k+k)%2=0 by omega,show (k+k)/2=k by omega,
        strategy_entry] at *
      exact (congrArg (· = b) (aq k)).symm.to_iff
    by_cases h' : k+k+1 = j
    · subst j
      cases i
      · change Q = playCode q at aq
        rw [aq]
        simp [move,show (k+k+1)%2=1 by omega,show (k+k+1)/2=k by omega,
          playCode,mem_graph]
      · simp [move,show (k+k+1)%2=1 by omega,strategy_entry]
    · simp [h,h',Ne.symm h']
  constructor
  · rintro ⟨k,hk,d,hd,a,u⟩
    obtain ⟨l,rfl⟩ := mem_range.mp hk
    obtain rfl := (plus_iff z _ _ hd).mp a
    exact ((r l).mp u).2
  · intro e
    exact ⟨_,nat_mem_numbers (j/2),_,z.nat_mem _,
      (plus_iff z _ _ (z.nat_mem _)).mpr rfl,(r _).mpr ⟨by omega,e⟩⟩


def AddEntry (M t j b u : Z) : Prop := ∀ e ∈ M, e ∈ u ↔ e ∈ t ∨ e = pair j b

theorem addEntry_iff (z : ZFModel M) {t j b u : Z} (ht : t ∈ M) (hj : j ∈ M)
    (hb : b ∈ M) (hu : u ∈ M) : AddEntry M t j b u ↔ insert (pair j b) t = u := by
  constructor
  · intro h
    apply ZFSet.ext
    intro e
    rw [mem_insert_iff,or_comm]
    by_cases he : e ∈ M
    · exact (h e he).symm
    · constructor
      · rintro (k|rfl)
        · exact (he (z.down ht k)).elim
        · exact (he (z.ground.pair hj hb)).elim
      · exact fun k => (he (z.down hu k)).elim
  · rintro rfl e _
    rw [mem_insert_iff,or_comm]

theorem before_succ (p : ℕ → ℕ) (j : ℕ) :
    insert (pair (nat j) (nat (p j))) (listCode (before p j)) =
      listCode (before p (j+1)) := by
  apply ZFSet.ext
  intro e
  rw [mem_insert_iff]
  constructor
  · rintro (rfl|h)
    · exact before_digit.mpr ⟨j.lt_succ_self,rfl⟩
    · exact before_mono j.le_succ h
  · intro h
    obtain ⟨k,rfl⟩ := mem_range.mp h
    have d : pair (nat k.val) (nat ((before p (j+1)).get k)) ∈ listCode (before p (j+1)) :=
      mem_range.mpr ⟨k,rfl⟩
    obtain ⟨l,e⟩ := before_digit.mp d
    rw [← e]
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with a|a
    · exact Or.inr (before_digit.mpr ⟨a,rfl⟩)
    · exact Or.inl (congrArg (fun v => pair (nat v) (nat (p v))) a)

def Advance (M S Q : Z) (i : Bool) (_ t u : Z) :=
  ∃ j ∈ numbers, DomainAt t j ∧
    ∃ b ∈ numbers, Respond M S Q i t j b ∧ AddEntry M t j b u

theorem advance_iff (z : ZFModel M) (s : List ℕ → ℕ)
    {i : Bool} {q : ℕ → ℕ} {Q : Z} (aq : Against i q Q)
    (n : ℕ) (u : Z) (hu : u ∈ M) :
    Advance M (strategyCode s) Q i (nat 0) (listCode (before (run s q i) n)) u ↔
      listCode (before (run s q i) (n+1)) = u := by
  constructor
  · rintro ⟨j,hj,len,b,hb,r,a⟩
    obtain ⟨j,rfl⟩ := mem_range.mp hj
    obtain rfl := (domain_before _ _ _).mp len
    have e := (respond_iff z s aq _ _ _).mp r
    rw [← run_eq] at e
    subst b
    rwa [addEntry_iff z (listCode_mem z _) (z.nat_mem _) (z.nat_mem _) hu,before_succ] at a
  · rintro rfl
    refine ⟨_,nat_mem_numbers n,(domain_before _ _ _).mpr rfl,
      _,nat_mem_numbers (run s q i n),(respond_iff z s aq _ _ _).mpr ?_,
      (addEntry_iff z (listCode_mem z _) (z.nat_mem _) (z.nat_mem _) hu).mpr (before_succ _ _)⟩
    exact congrArg nat (run_eq s q i n).symm

def RunDigit (M S Q : Z) (i : Bool) (j b : Z) :=
  ∃ t ∈ M, iteration M (Advance M S Q i) (nat 0) (nat 0) j t ∧ Respond M S Q i t j b

theorem runDigit_iff (z : ZFModel M) (s : List ℕ → ℕ)
    {i : Bool} {q : ℕ → ℕ} {Q : Z} (aq : Against i q Q)
    (n : ℕ) (b : Z) :
    RunDigit M (strategyCode s) Q i (nat n) b ↔ nat (run s q i n) = b := by
  have start : listCode (before (run s q i) 0) = nat 0 := by
    apply ZFSet.ext
    intro e; rw [listCode,mem_range]; simp [before,nat]
  have e (t : Z) (ht : t ∈ M) := iteration_iff z (S:=Advance M (strategyCode s) Q i)
    (p:=fun k => listCode (before (run s q i) k)) (fun _ => listCode_mem z _)
    (advance_iff z s aq) n ht
  unfold RunDigit
  rw [← show iteration M (Advance M (strategyCode s) Q i) (nat 0) (listCode (before (run s q i) 0)) =
    iteration M (Advance M (strategyCode s) Q i) (nat 0) (nat 0) from by rw [start]]
  constructor
  · rintro ⟨t,ht,f,r⟩
    obtain rfl := (e _ ht).mp f
    rw [respond_iff z s aq,←run_eq] at r
    exact r
  · intro h
    refine ⟨_,listCode_mem z _,(e _ (listCode_mem z _)).mpr rfl,?_⟩
    rwa [respond_iff z s aq,←run_eq]


theorem respondFormula (z : ZFModel M) {C : Context M}
    {S Q T J B : C.Space → Z} (s : C.Reads S) (q : C.Reads Q)
    (i : Bool) (t : C.Reads T) (j : C.Reads J) (b : C.Reads B)
    (N : C.Reads (fun _ => numbers)) (o : C.Reads (fun _ => nat 0)) :
    C.Expresses (fun a => Respond M (S a) (Q a) i (T a) (J a) (B a)) := by
  unfold Respond
  apply bex z N
  apply existsIn
  apply Expresses.conj (plus_arith z C.here.lift C.here.lift C.more.here o.lift.lift)
  apply Expresses.disj
  · apply Expresses.conj (C.more.here.eq j.lift.lift)
    cases i
    · exact (t.lift.lift.opair b.lift.lift z).mem s.lift.lift
    · exact q.lift.lift.eq b.lift.lift
  · apply Expresses.conj (succFormula C.more.here j.lift.lift)
    cases i
    · exact (C.here.lift.opair b.lift.lift z).mem q.lift.lift
    · exact (t.lift.lift.opair b.lift.lift z).mem s.lift.lift

theorem advanceFormula (z : ZFModel M) {C : Context M}
    {S Q T U : C.Space → Z} (s : C.Reads S) (q : C.Reads Q)
    (i : Bool) (t : C.Reads T) (u : C.Reads U)
    (N : C.Reads (fun _ => numbers)) (o : C.Reads (fun _ => nat 0)) :
    C.Expresses (fun a => Advance M (S a) (Q a) i (nat 0) (T a) (U a)) := by
  unfold Advance
  apply bex z N
  apply Expresses.conj
  · unfold DomainAt
    apply ball z N.lift
    apply Expresses.iff (C.more.here.mem C.here.lift)
    apply bex z N.lift.lift
    exact (C.more.here.lift.opair C.more.more.here z).mem t.lift.lift.lift
  apply bex z N.lift
  apply Expresses.conj (respondFormula z s.lift.lift q.lift.lift i t.lift.lift
    C.here.lift C.more.here N.lift.lift o.lift.lift)
  unfold AddEntry
  apply allIn
  exact (C.more.more.here.mem u.lift.lift.lift).iff
    ((C.more.more.here.mem t.lift.lift.lift).disj
      (C.more.more.here.eq (C.here.lift.lift.opair C.more.here.lift z)))

theorem runDigitFormula (z : ZFModel M) {C : Context M}
    {S Q J B : C.Space → Z} (s : C.Reads S) (q : C.Reads Q)
    (i : Bool) (j : C.Reads J) (b : C.Reads B)
    (N : C.Reads (fun _ => numbers)) (o : C.Reads (fun _ => nat 0)) :
    C.Expresses (fun a => RunDigit M (S a) (Q a) i (J a) (B a)) := by
  unfold RunDigit
  apply existsIn
  apply Expresses.conj
  · unfold iteration
    apply existsIn
    apply Expresses.conj ((o.lift.lift.opair o.lift.lift z).mem C.more.here)
    apply Expresses.conj
    · apply allIn
      exact ((o.lift.lift.lift.opair C.more.more.here z).mem C.more.here.lift).imp
        (C.more.more.here.eq o.lift.lift.lift)
    apply Expresses.conj
    · apply ball z j.lift.lift
      apply allIn
      apply Expresses.imp (succFormula C.more.more.here.lift C.more.more.more.here)
      apply allIn
      apply Expresses.imp ((C.more.more.here.lift.lift.opair C.more.more.more.more.here z).mem
        C.more.here.lift.lift.lift)
      apply allIn
      exact ((C.more.more.more.here.lift.lift.opair C.more.more.more.more.more.here z).mem
        C.more.here.lift.lift.lift.lift).iff
          (advanceFormula z s.lift.lift.lift.lift.lift.lift q.lift.lift.lift.lift.lift.lift i
            C.more.more.more.more.here.lift C.more.more.more.more.more.here
            N.lift.lift.lift.lift.lift.lift o.lift.lift.lift.lift.lift.lift)
    · exact (j.lift.lift.opair C.here.lift z).mem C.more.here
  · exact respondFormula z s.lift q.lift i C.here j.lift b.lift N.lift o.lift

theorem run_mem (z : ZFModel M) {s : List ℕ → ℕ} (hs : strategyCode s ∈ M)
    {i : Bool} {q : ℕ → ℕ} {Q : Z} (hq : Q ∈ M) (aq : Against i q Q) :
    playIn M (run s q i) := by
  let v := [strategyCode s,Q,numbers,nat 0]
  let P := fun u => ∃ j ∈ numbers, ∃ b ∈ numbers,
    u = pair j b ∧ RunDigit M (strategyCode s) Q i j b
  have hm : ZFSet.sep P (prod numbers numbers) ∈ M := by
    apply z.separate (z.ground.prod z.infinity z.infinity) v
      (by simp [v,hs,hq,z.infinity,z.nat_mem])
    let C := root M v
    have S := param (v:=v) hs 0 (by simp [v]) rfl
    have R := param (v:=v) hq 1 (by simp [v]) rfl
    have N := param (v:=v) z.infinity 2 (by simp [v]) rfl
    have o := param (v:=v) (z.nat_mem 0) 3 (by simp [v]) rfl
    unfold P
    apply bex z N.lift
    apply bex z N.lift.lift
    exact (C.here.lift.lift.eq (C.more.here.lift.opair C.more.more.here z)).conj
      (runDigitFormula z S.lift.lift.lift R.lift.lift.lift i C.more.here.lift
        C.more.more.here N.lift.lift.lift o.lift.lift.lift)
  unfold playIn
  convert hm using 1
  apply ZFSet.ext
  intro u
  rw [mem_sep]
  constructor
  · intro h
    obtain ⟨j,rfl⟩ := mem_range.mp h
    exact ⟨pair_mem_prod.mpr ⟨nat_mem_numbers _,nat_mem_numbers _⟩,_,nat_mem_numbers j,
      _,nat_mem_numbers _,rfl,(runDigit_iff z s aq _ _).mpr rfl⟩
  · rintro ⟨_,j,hj,b,_,rfl,d⟩
    obtain ⟨n,rfl⟩ := mem_range.mp hj
    exact (mem_graph _ n _).mpr ((runDigit_iff z s aq n b).mp d)

end IU821Internal
