import IUWholePrefixClassUpper

/-! The exact finite-word descendant banks underlying interval placement. -/
universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function MeasureTheory Order
set_option linter.style.haveILetI false
noncomputable section

abbrev TypedValue (L : LadderSystem.{u}) :=
  Σ r : Ordinal.{u}, (FS L r).carrier

inductive SameValue (L : LadderSystem.{u}) : TypedValue L → TypedValue L → Prop
  | atRank (r : Ordinal.{u}) (x y : (FS L r).carrier) (h : (FS L r).rel x y) :
      SameValue L ⟨r,x⟩ ⟨r,y⟩

theorem sameValue_rank {L : LadderSystem.{u}} {x y : TypedValue L} (h : SameValue L x y) :
    x.1 = y.1 := by cases h; rfl

theorem sameValue_of_sameRank {L : LadderSystem.{u}} {r : Ordinal.{u}}
    {x y : (FS L r).carrier} : SameValue L ⟨r,x⟩ ⟨r,y⟩ ↔ (FS L r).rel x y := by
  constructor
  · intro h
    cases h with
    | atRank _ _ _ h => exact h
  · exact SameValue.atRank _ _ _

theorem sameValue_symm {L : LadderSystem.{u}} {x y : TypedValue L} (h : SameValue L x y) :
    SameValue L y x := by
  cases h with
  | atRank r x y h => exact SameValue.atRank r y x ((FS L r).equiv.symm h)

structure ChildView (L : LadderSystem.{u}) (r : Ordinal.{u}) (A : Code) where
  rank : ℕ → Ordinal.{u}
  tag : ℕ → ℕ
  le : ∀ n, rank n ≤ r
  lt : 0 < r → ∀ n, rank n < r
  get : ∀ n, A.carrier → (FS L (rank n)).carrier
  meas : ∀ n, Measurable (get n)
  points : ∀ n, get n A.point = (FS L (rank n)).point
  forth : ∀ x y, A.rel x y → ∀ n, ∃ m, tag n = tag m ∧
    SameValue L ⟨rank n,get n x⟩ ⟨rank m,get m y⟩
  reflect : 0 < r → ∀ x y,
    (∀ n, ∃ m, tag n = tag m ∧ SameValue L ⟨rank n,get n x⟩ ⟨rank m,get m y⟩) →
    (∀ m, ∃ n, tag n = tag m ∧ SameValue L ⟨rank n,get n x⟩ ⟨rank m,get m y⟩) →
    A.rel x y

def zeroChild (L : LadderSystem.{u}) : ChildView L 0 (FS L 0) where
  rank := fun _ => 0
  tag := fun _ => 0
  le := fun _ => le_rfl
  lt := fun h => (lt_irrefl _ h).elim
  get := fun _ _ => (FS L 0).point
  meas := fun _ => measurable_const
  points := fun _ => rfl
  forth := fun _ _ _ n => ⟨n,rfl,SameValue.atRank _ _ _ ((FS L 0).equiv.refl _)⟩
  reflect := fun h => (lt_irrefl _ h).elim

def successorChild (L : LadderSystem.{u}) (r : Ordinal.{u}) :
    ChildView L (r + 1) (Jump (FS L r)) where
  rank := fun _ => r
  tag := fun _ => 0
  le := fun _ => le_self_add
  lt := fun _ _ => by simpa only [Order.succ_eq_add_one] using Order.lt_succ r
  get := fun n x => x n
  meas := fun n => measurable_pi_apply n
  points := fun _ => rfl
  forth := fun _ _ h n => ⟨(h.1 n).choose,rfl,SameValue.atRank _ _ _ (h.1 n).choose_spec⟩
  reflect := by
    intro _ x y h k
    exact ⟨fun n => ⟨(h n).choose, sameValue_of_sameRank.1 (h n).choose_spec.2⟩,
      fun m => ⟨(k m).choose, sameValue_of_sameRank.1 (k m).choose_spec.2⟩⟩

def limitChild (L : LadderSystem.{u}) (r : Ordinal.{u}) (h : IsSuccLimit r) :
    ChildView L r (Product fun n => FS L (L.stages r h n).1) where
  rank := fun n => (L.stages r h n).1
  tag := id
  le := fun n => (L.stages r h n).2.le
  lt := fun _ n => (L.stages r h n).2
  get := fun n x => x n
  meas := fun n => measurable_pi_apply n
  points := fun _ => rfl
  forth := fun _ _ h n => ⟨n,rfl,SameValue.atRank _ _ _ (h n)⟩
  reflect := by
    intro _ x y h _ n
    obtain ⟨m,hm,hv⟩ := h n
    change n = m at hm
    subst m
    exact sameValue_of_sameRank.1 hv

def changeChildCode {L : LadderSystem.{u}} {r : Ordinal.{u}} {A B : Code}
    (e : A = B) (V : ChildView L r A) : ChildView L r B := e ▸ V

theorem changeChild_rank {L : LadderSystem.{u}} {r : Ordinal.{u}} {A B : Code}
    (e : A = B) (V : ChildView L r A) (n : ℕ) :
    (changeChildCode e V).rank n = V.rank n := by cases e; rfl

theorem changeChild_tag {L : LadderSystem.{u}} {r : Ordinal.{u}} {A B : Code}
    (e : A = B) (V : ChildView L r A) (n : ℕ) :
    (changeChildCode e V).tag n = V.tag n := by cases e; rfl

def children (L : LadderSystem.{u}) (r : Ordinal.{u}) :
    ChildView L r (FS L r) :=
  Ordinal.limitRecOn r (zeroChild L)
    (fun r _ => changeChildCode (fs_add_one L r).symm (successorChild L r))
    (fun r h _ => changeChildCode (fs_limit L h).symm (limitChild L r h))

theorem childSuccRank (L : LadderSystem.{u}) (r : Ordinal.{u}) (n : ℕ) :
    (children L (r+1)).rank n = r := by
  simp only [children, Ordinal.limitRecOn_add_one, changeChild_rank, successorChild]

theorem childSuccTag (L : LadderSystem.{u}) (r : Ordinal.{u}) (n : ℕ) :
    (children L (r+1)).tag n = 0 := by
  simp only [children, Ordinal.limitRecOn_add_one, changeChild_tag, successorChild]

theorem childLimitTag (L : LadderSystem.{u}) (r : Ordinal.{u}) (h : IsSuccLimit r) (n : ℕ) :
    (children L r).tag n = n := by
  rw [children, Ordinal.limitRecOn_limit _ _ _ _ h, changeChild_tag]
  rfl

def child (L : LadderSystem.{u}) (x : TypedValue L) (n : ℕ) : TypedValue L :=
  ⟨(children L x.1).rank n,(children L x.1).get n x.2⟩

def walk (L : LadderSystem.{u}) (x : TypedValue L) : List ℕ → TypedValue L
  | [] => x
  | n :: p => walk L (child L x n) p

def walkRank (L : LadderSystem.{u}) (r : Ordinal.{u}) : List ℕ → Ordinal.{u}
  | [] => r
  | n :: p => walkRank L ((children L r).rank n) p

def walkRead (L : LadderSystem.{u}) (r : Ordinal.{u}) (x : (FS L r).carrier) :
    (p : List ℕ) → (FS L (walkRank L r p)).carrier
  | [] => x
  | n :: p => walkRead L ((children L r).rank n) ((children L r).get n x) p

theorem walk_equation (L : LadderSystem.{u}) (r : Ordinal.{u}) (x : (FS L r).carrier)
    (p : List ℕ) : walk L ⟨r,x⟩ p = ⟨walkRank L r p,walkRead L r x p⟩ := by
  induction p generalizing r with
  | nil => rfl
  | cons n p ih => exact ih _ _

theorem walkRead_measurable (L : LadderSystem.{u}) (r : Ordinal.{u}) (p : List ℕ) :
    Measurable (fun x : (FS L r).carrier => walkRead L r x p) := by
  induction p generalizing r with
  | nil => exact measurable_id
  | cons n p ih => exact (ih _).comp ((children L r).meas n)

theorem walkRank_le (L : LadderSystem.{u}) (r : Ordinal.{u}) (p : List ℕ) :
    walkRank L r p ≤ r := by
  induction p generalizing r with
  | nil => exact le_rfl
  | cons n p ih => exact (ih _).trans ((children L r).le n)

theorem walkRank_cons_lt (L : LadderSystem.{u}) {r : Ordinal.{u}} (hr : 0 < r)
    (n : ℕ) (p : List ℕ) : walkRank L r (n :: p) < r :=
  (walkRank_le L _ p).trans_lt ((children L r).lt hr n)

theorem child_forth {L : LadderSystem.{u}} {x y : TypedValue L}
    (h : SameValue L x y) (n : ℕ) :
    ∃ m, (children L x.1).tag n = (children L y.1).tag m ∧ SameValue L (child L x n) (child L y m) := by
  cases h with
  | atRank r x y h => exact (children L r).forth x y h n

theorem walk_forth {L : LadderSystem.{u}} {x y : TypedValue L}
    (h : SameValue L x y) (p : List ℕ) :
    ∃ q, q.length = p.length ∧ SameValue L (walk L x p) (walk L y q) := by
  induction p generalizing x y with
  | nil => exact ⟨[],rfl,h⟩
  | cons n p ih =>
    obtain ⟨m,_,hm⟩ := child_forth h n
    obtain ⟨q,hq,hmatch⟩ := ih hm
    exact ⟨m :: q,by simp [hq],hmatch⟩

def rootTag (L : LadderSystem.{u}) (r : Ordinal.{u}) : List ℕ → ℕ
  | [n] => (children L r).tag n + 1
  | _ => 0

theorem walk_forth_with_tags {L : LadderSystem.{u}} {r : Ordinal.{u}}
    {x y : (FS L r).carrier} (h : (FS L r).rel x y) (n : ℕ) (p : List ℕ) :
    ∃ m q, q.length = p.length ∧ rootTag L r (n :: p) = rootTag L r (m :: q) ∧
      SameValue L (walk L ⟨r,x⟩ (n :: p)) (walk L ⟨r,y⟩ (m :: q)) := by
  obtain ⟨m,hm,hxy⟩ := child_forth (sameValue_of_sameRank.2 h) n
  obtain ⟨q,hq,hmatch⟩ := walk_forth hxy p
  refine ⟨m,q,hq,?_,hmatch⟩
  cases p with
  | nil =>
    have hq' : q = [] := List.length_eq_zero_iff.1 hq
    subst q
    simp [rootTag,hm]
  | cons j p =>
    cases q with
    | nil => simp at hq
    | cons k q => rfl

theorem walk_append (L : LadderSystem.{u}) (x : TypedValue L) (p q : List ℕ) :
    walk L x (p ++ q) = walk L (walk L x p) q := by
  induction p generalizing x with
  | nil => rfl
  | cons n p ih => exact ih _

def bankActive (L : LadderSystem.{u}) (a r : Ordinal.{u}) (p : List ℕ) : Prop :=
  p ≠ [] ∧ walkRank L a p = r

def bankTag (L : LadderSystem.{u}) (a r : Ordinal.{u}) (p : List ℕ) : ℕ := by
  classical
  exact if bankActive L a r p then rootTag L a p else 0

def bankRead (L : LadderSystem.{u}) (a r : Ordinal.{u}) (x : (FS L a).carrier)
    (p : List ℕ) : (FS L r).carrier := by
  classical
  exact if h : bankActive L a r p then cast (congrArg (fun q => (FS L q).carrier) h.2)
    (walkRead L a x p) else (FS L r).point

theorem bankRead_measurable (L : LadderSystem.{u}) (a r : Ordinal.{u}) (p : List ℕ) :
    Measurable (fun (x : (FS L a).carrier) => bankRead L a r x p) := by
  classical
  by_cases hp : bankActive L a r p
  · have e := hp.2
    subst r
    simpa only [bankRead,dite_eq_left hp,cast_eq] using walkRead_measurable L a p
  · simpa only [bankRead,dite_eq_right hp] using
      (measurable_const : Measurable (fun _ : (FS L a).carrier => (FS L r).point))

theorem bankValue_eq_walk {L : LadderSystem.{u}} {a r : Ordinal.{u}}
    (x : (FS L a).carrier) {p : List ℕ} (h : bankActive L a r p) :
    (⟨r,bankRead L a r x p⟩ : TypedValue L) = walk L ⟨a,x⟩ p := by
  have e := h.2
  subst r
  rw [walk_equation]
  simp only [bankRead,dite_eq_left h,cast_eq]

theorem bankValue_default {L : LadderSystem.{u}} {a r : Ordinal.{u}}
    (x : (FS L a).carrier) {p : List ℕ} (h : ¬ bankActive L a r p) :
    bankRead L a r x p = (FS L r).point := dite_eq_right h

def BankMatches (L : LadderSystem.{u}) (a r : Ordinal.{u})
    (x y : (FS L a).carrier) (p q : List ℕ) : Prop :=
  bankTag L a r p = bankTag L a r q ∧
    (FS L r).rel (bankRead L a r x p) (bankRead L a r y q)

def BankRosterEq (L : LadderSystem.{u}) (a r : Ordinal.{u})
    (x y : (FS L a).carrier) : Prop :=
  (∀ p, ∃ q, BankMatches L a r x y p q) ∧ (∀ q, ∃ p, BankMatches L a r x y p q)

theorem bankForth {L : LadderSystem.{u}} {a r : Ordinal.{u}} {x y : (FS L a).carrier}
    (h : (FS L a).rel x y) (p : List ℕ) : ∃ q, BankMatches L a r x y p q := by
  classical
  by_cases hp : bankActive L a r p
  · cases p with
    | nil => exact (hp.1 rfl).elim
    | cons n p =>
      obtain ⟨m,q,_,htags,hmatch⟩ := walk_forth_with_tags h n p
      have hrank := sameValue_rank hmatch
      simp only [walk_equation] at hrank
      have hq : bankActive L a r (m :: q) := ⟨List.cons_ne_nil _ _,hrank.symm.trans hp.2⟩
      refine ⟨m :: q, ?_, ?_⟩
      · simpa only [bankTag,ite_eq_left hp,ite_eq_left hq] using htags
      · apply sameValue_of_sameRank.1
        rw [bankValue_eq_walk x hp,bankValue_eq_walk y hq]
        exact hmatch
  · refine ⟨p,rfl,?_⟩
    rw [bankValue_default x hp,bankValue_default y hp]
    exact (FS L r).equiv.refl _

theorem bankRosterOfFS {L : LadderSystem.{u}} {a r : Ordinal.{u}} {x y : (FS L a).carrier}
    (h : (FS L a).rel x y) : BankRosterEq L a r x y := by
  refine ⟨bankForth h,fun q => ?_⟩
  obtain ⟨p,hp,hv⟩ := bankForth ((FS L a).equiv.symm h) q
  exact ⟨p,hp.symm,(FS L r).equiv.symm hv⟩

theorem bankTagPositive {L : LadderSystem.{u}} {a r : Ordinal.{u}} {p : List ℕ}
    (h : 0 < bankTag L a r p) : ∃ n, p = [n] ∧ bankActive L a r p := by
  classical
  by_cases hp : bankActive L a r p
  · rw [bankTag,ite_eq_left hp] at h
    cases p with
    | nil => exact (hp.1 rfl).elim
    | cons n p =>
      cases p with
      | nil => exact ⟨n,rfl,hp⟩
      | cons m p =>
        exact (lt_irrefl 0 h).elim
  · rw [bankTag,ite_eq_right hp] at h
    exact (lt_irrefl 0 h).elim

theorem bankRootForth {L : LadderSystem.{u}} {a : Ordinal.{u}} (ha : 0 < a)
    {x y : (FS L a).carrier} (h : ∀ r < a, BankRosterEq L a r x y) (n : ℕ) :
    ∃ m, (children L a).tag n = (children L a).tag m ∧
      SameValue L (child L ⟨a,x⟩ n) (child L ⟨a,y⟩ m) := by
  classical
  let r := (children L a).rank n
  have hp : bankActive L a r [n] := ⟨List.cons_ne_nil _ _,rfl⟩
  have hn : 0 < bankTag L a r [n] := by simp [bankTag, hp,rootTag]
  obtain ⟨q,ht,hv⟩ := (h r ((children L a).lt ha n)).1 [n]
  obtain ⟨m,rfl,hm⟩ := bankTagPositive (ht ▸ hn)
  have ht' : (children L a).tag n + 1 = (children L a).tag m + 1 := by
    simpa only [bankTag,ite_eq_left hp,ite_eq_left hm,rootTag] using ht
  refine ⟨m,Nat.add_right_cancel ht',?_⟩
  have hsame := sameValue_of_sameRank.2 hv
  rw [bankValue_eq_walk x hp,bankValue_eq_walk y hm] at hsame
  exact hsame

/-- Entire word-bank equality is exactly the original FS comparison.
This comparison does not use list order or injective rosters. -/
theorem bankComplete {L : LadderSystem.{u}} {a : Ordinal.{u}} (ha : 0 < a)
    (x y : (FS L a).carrier) :
    (∀ r < a, BankRosterEq L a r x y) ↔ (FS L a).rel x y := by
  constructor
  · intro h
    have h' (r) (hr : r < a) : BankRosterEq L a r y x := by
      constructor
      · intro p
        obtain ⟨q,ht,hv⟩ := (h r hr).2 p
        exact ⟨q,ht.symm,(FS L r).equiv.symm hv⟩
      · intro q
        obtain ⟨p,ht,hv⟩ := (h r hr).1 q
        exact ⟨p,ht.symm,(FS L r).equiv.symm hv⟩
    apply (children L a).reflect ha x y (bankRootForth ha h)
    intro m
    obtain ⟨n,ht,hv⟩ := bankRootForth ha h' m
    exact ⟨n,ht.symm,sameValue_symm hv⟩
  · exact fun h _ _ => bankRosterOfFS h

/-- Every earlier child read in an entry is already present in the
unfolded roster, including when the entry is a default. -/
theorem bankClosed {L : LadderSystem.{u}} {a r : Ordinal.{u}}
    (x : (FS L a).carrier) (p : List ℕ) (n : ℕ) :
    ∃ q : List ℕ, bankRead L a ((children L r).rank n) x q =
      (children L r).get n (bankRead L a r x p) := by
  classical
  by_cases hp : bankActive L a r p
  · let q := p ++ [n]
    have hw : walk L ⟨a,x⟩ q = child L ⟨r,bankRead L a r x p⟩ n := by
      rw [walk_append,← bankValue_eq_walk x hp]
      rfl
    have hq : bankActive L a ((children L r).rank n) q := by
      refine ⟨by simp [q],?_⟩
      exact (congrArg Sigma.fst (walk_equation L a x q)).symm.trans (congrArg Sigma.fst hw)
    have he := (bankValue_eq_walk x hq).trans hw
    exact ⟨q,heq_iff_eq.1 (Sigma.mk.inj he).2⟩
  · refine ⟨[],?_⟩
    rw [bankValue_default x hp, (children L r).points]
    exact bankValue_default x (fun h => h.1 rfl)

def BankPrefix (L : LadderSystem.{u}) (a γ : Ordinal.{u}) (x y : (FS L a).carrier) : Prop :=
  ∀ r : Rank a, r.1 < γ → BankRosterEq L a r.1 x y

abbrev BankClass (L : LadderSystem.{u}) (a γ : Ordinal.{u}) (x₀ : (FS L a).carrier) :=
  {x : (FS L a).carrier // BankPrefix L a γ x x₀}

theorem bankPrefix_top {L : LadderSystem.{u}} {a : Ordinal.{u}} (ha : 0 < a)
    (x y : (FS L a).carrier) :
    BankPrefix L a a x y ↔ (FS L a).rel x y :=
  ⟨fun h => (bankComplete ha x y).1 (fun r hr => h ⟨r,hr⟩ hr),
    fun h _ _ => bankRosterOfFS h⟩

theorem bankRosterEquiv (L : LadderSystem.{u}) (a r : Ordinal.{u}) :
    Equivalence (BankRosterEq L a r) := by
  refine ⟨fun x => ⟨fun p => ⟨p,rfl,(FS L r).equiv.refl _⟩,
    fun p => ⟨p,rfl,(FS L r).equiv.refl _⟩⟩, ?_, ?_⟩
  · intro x y h
    constructor
    · intro p
      obtain ⟨q,ht,hv⟩ := h.2 p
      exact ⟨q,ht.symm,(FS L r).equiv.symm hv⟩
    · intro q
      obtain ⟨p,ht,hv⟩ := h.1 q
      exact ⟨p,ht.symm,(FS L r).equiv.symm hv⟩
  · intro x y z h k
    constructor
    · intro p
      obtain ⟨q,ht,hv⟩ := h.1 p
      obtain ⟨s,ht',hv'⟩ := k.1 q
      exact ⟨s,ht.trans ht',(FS L r).equiv.trans hv hv'⟩
    · intro s
      obtain ⟨q,ht,hv⟩ := k.2 s
      obtain ⟨p,ht',hv'⟩ := h.2 q
      exact ⟨p,ht'.trans ht,(FS L r).equiv.trans hv' hv⟩

theorem bankPrefixEquiv (L : LadderSystem.{u}) (a γ : Ordinal.{u}) :
    Equivalence (BankPrefix L a γ) :=
  ⟨fun x r _ => (bankRosterEquiv L a r.1).refl x,
    fun h r hr => (bankRosterEquiv L a r.1).symm (h r hr),
    fun h k r hr => (bankRosterEquiv L a r.1).trans (h r hr) (k r hr)⟩

theorem bankRosterBorel (L : LadderSystem.{u}) (a r : Ordinal.{u}) :
    MeasurableSet {p : (FS L a).carrier × (FS L a).carrier | BankRosterEq L a r p.1 p.2} := by
  have h (p q : List ℕ) : MeasurableSet
      {z : (FS L a).carrier × (FS L a).carrier | BankMatches L a r z.1 z.2 p q} := by
    by_cases ht : bankTag L a r p = bankTag L a r q
    · simp only [BankMatches, ht, true_and]
      let f (z : (FS L a).carrier × (FS L a).carrier) : (FS L r).carrier × (FS L r).carrier :=
        (bankRead L a r z.1 p,bankRead L a r z.2 q)
      have hf : Measurable f := ((bankRead_measurable L a r p).comp measurable_fst).prodMk
        ((bankRead_measurable L a r q).comp measurable_snd)
      exact (fsBorel L r).preimage hf
    · simp [BankMatches,ht]
  convert (MeasurableSet.iInter fun p => MeasurableSet.iUnion (h p)).inter
    (MeasurableSet.iInter fun q => MeasurableSet.iUnion fun p => h p q) using 1
  ext z
  simp only [BankRosterEq,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_iUnion]

theorem bankPrefixBorel (L : LadderSystem.{u}) (a γ : Ordinal.{u}) (hc : Countable (Iio a)) :
    MeasurableSet {p : (FS L a).carrier × (FS L a).carrier | BankPrefix L a γ p.1 p.2} := by
  haveI := hc
  have h (r : Rank a) : MeasurableSet
      {z : (FS L a).carrier × (FS L a).carrier | r.1 < γ → BankRosterEq L a r.1 z.1 z.2} := by
    by_cases h : r.1 < γ
    · simpa only [h,true_implies] using bankRosterBorel L a r.1
    · simp [h]
  convert MeasurableSet.iInter h using 1
  ext z
  simp only [BankPrefix,mem_ofPred_eq,mem_iInter]

abbrev Covered {a : Ordinal.{u}} (L : LadderSystem.{u}) (γ : Ordinal.{u})
    (x₀ : (FS L a).carrier) (r : Rank a) :=
  {q : BankClass L a γ x₀ × (FS L r.1).carrier //
     ∃ p, (FS L r.1).rel q.2 (bankRead L a r.1 q.1.1 p)}

def CoveredRel {a γ : Ordinal.{u}} {L : LadderSystem.{u}} {x₀ : (FS L a).carrier}
    {r : Rank a} (x y : Covered L γ x₀ r) : Prop :=
  (FS L r.1).rel x.1.2 y.1.2

theorem sameValue_of_bank {L : LadderSystem.{u}} {a r s : Ordinal.{u}}
    {x : (FS L r).carrier} {y : (FS L a).carrier} {q : List ℕ}
    (h : SameValue L ⟨r,x⟩ ⟨s,bankRead L a s y q⟩) :
    (FS L r).rel x (bankRead L a r y q) := by
  have e : r = s := sameValue_rank h
  subst s
  exact sameValue_of_sameRank.1 h

def childPos {a : Ordinal.{u}} (L : LadderSystem.{u}) (r : Rank a) (n : ℕ) : Rank a :=
  ⟨(children L r.1).rank n, ((children L r.1).le n).trans_lt r.2⟩

def coveredChild {a γ : Ordinal.{u}} (L : LadderSystem.{u}) {x₀ : (FS L a).carrier}
    {r : Rank a} (n : ℕ) (x : Covered L γ x₀ r) :
    Covered L γ x₀ (childPos L r n) := by
  refine ⟨(x.1.1, (children L r.1).get n x.1.2), ?_⟩
  obtain ⟨p,hp⟩ := x.2
  obtain ⟨m,_,hm⟩ := (children L r.1).forth _ _ hp n
  obtain ⟨q,hq⟩ := bankClosed x.1.1.1 p m
  rw [← hq] at hm
  exact ⟨q,sameValue_of_bank hm⟩

theorem coveredChild_measurable {a γ : Ordinal.{u}} (L : LadderSystem.{u})
    {x₀ : (FS L a).carrier} {r : Rank a} (n : ℕ) :
    Measurable (coveredChild (γ := γ) (x₀ := x₀) (r := r) L n) :=
  ((measurable_fst.comp measurable_subtype_coe).prodMk
    (((children L r.1).meas n).comp (measurable_snd.comp measurable_subtype_coe))).subtype_mk

def coveredChildAt {a γ : Ordinal.{u}} (L : LadderSystem.{u})
    {x₀ : (FS L a).carrier} {r p : Rank a} (n : ℕ) (e : childPos L r n = p) :
    Covered L γ x₀ r → Covered L γ x₀ p := by
  subst p
  exact coveredChild L n

theorem coveredChildAt_measurable {a γ : Ordinal.{u}} (L : LadderSystem.{u})
    {x₀ : (FS L a).carrier} {r p : Rank a} (n : ℕ) (e : childPos L r n = p) :
    Measurable (coveredChildAt (γ := γ) (x₀ := x₀) L n e) := by
  subst p
  exact coveredChild_measurable L n

theorem coveredChildAt_value {a γ : Ordinal.{u}} (L : LadderSystem.{u})
    {x₀ : (FS L a).carrier} {r p : Rank a} (n : ℕ) (e : childPos L r n = p)
    (x : Covered L γ x₀ r) :
    (⟨p.1, (coveredChildAt L n e x).1.2⟩ : TypedValue L) = child L ⟨r.1,x.1.2⟩ n := by
  subst p
  rfl

theorem coveredOldDictionary {a γ : Ordinal.{u}} (L : LadderSystem.{u})
    (x₀ : (FS L a).carrier) (r : Rank a) (hr : r.1 < γ) :
    NatReads (CoveredRel (L := L) (γ := γ) (x₀ := x₀) (r := r)) := by
  let f (u : Covered L γ x₀ r) := u.1.2
  have hf : Measurable f := measurable_snd.comp measurable_subtype_coe
  have h (u : Covered L γ x₀ r) : ∃ q : List ℕ, (FS L r.1).rel (f u) (bankRead L a r.1 x₀ q) := by
    obtain ⟨p,hp⟩ := u.2
    obtain ⟨q,_,hq⟩ := (u.1.1.2 r hr).1 p
    exact ⟨q,(FS L r.1).equiv.trans hp hq⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (List ℕ)
  exact dictionaryRead f hf (fsBorel L _) (fun n => bankRead L a r.1 x₀ (e n)) (by
    intro u
    obtain ⟨q,hq⟩ := h u
    obtain ⟨n,rfl⟩ := he q
    exact ⟨n,hq⟩)

theorem coveredSuccCompare {a γ : Ordinal.{u}} (L : LadderSystem.{u})
    {x₀ : (FS L a).carrier} {r p : Rank a} (hpos : 0 < r.1)
    (htag : ∀ n, (children L r.1).tag n = 0) (e : ∀ n, childPos L r n = p)
    (x y : Covered L γ x₀ r) :
    CoveredRel x y ↔
      RosterEq (fun u v : (Covered L γ x₀ r) × ℕ =>
        CoveredRel (coveredChildAt L u.2 (e u.2) u.1) (coveredChildAt L v.2 (e v.2) v.1)) x y := by
  have h (n m) :
      CoveredRel (coveredChildAt L n (e n) x) (coveredChildAt L m (e m) y) ↔
        SameValue L (child L ⟨r.1,x.1.2⟩ n) (child L ⟨r.1,y.1.2⟩ m) := by
    rw [← coveredChildAt_value L n (e n) x,← coveredChildAt_value L m (e m) y]
    exact sameValue_of_sameRank.symm
  constructor
  · intro hxy
    constructor
    · intro n
      obtain ⟨m,_,hm⟩ := (children L r.1).forth _ _ hxy n
      exact ⟨m,(h n m).2 hm⟩
    · intro m
      obtain ⟨n,_,hn⟩ := (children L r.1).forth _ _ ((FS L r.1).equiv.symm hxy) m
      exact ⟨n,(h n m).2 (sameValue_symm hn)⟩
  · intro ⟨h₁,h₂⟩
    apply (children L r.1).reflect hpos x.1.2 y.1.2
    · intro n
      obtain ⟨m,hm⟩ := h₁ n
      exact ⟨m,(htag n).trans (htag m).symm,(h n m).1 hm⟩
    · intro m
      obtain ⟨n,hn⟩ := h₂ m
      exact ⟨n,(htag n).trans (htag m).symm,(h n m).1 hn⟩

theorem coveredLimitCompare {a γ : Ordinal.{u}} (L : LadderSystem.{u})
    {x₀ : (FS L a).carrier} {r : Rank a} (hl : IsSuccLimit r.1)
    (x y : Covered L γ x₀ r) :
    CoveredRel x y ↔ ∀ n, CoveredRel (coveredChild L n x) (coveredChild L n y) := by
  constructor
  · intro h n
    obtain ⟨m,hm,hv⟩ := (children L r.1).forth _ _ h n
    rw [childLimitTag L _ hl,childLimitTag L _ hl] at hm
    subst m
    exact sameValue_of_sameRank.1 hv
  · intro h
    apply (children L r.1).reflect hl.pos x.1.2 y.1.2
    · intro n
      exact ⟨n,rfl,sameValue_of_sameRank.2 (h n)⟩
    · intro n
      exact ⟨n,rfl,sameValue_of_sameRank.2 (h n)⟩

theorem readsRosterOfNat {Z : Type*} [MeasurableSpace Z]
    {R : (Z × ℕ) → (Z × ℕ) → Prop} (h : NatReads R) : Reads (RosterEq R) Cantor :=
  (readsRowOfNat h (fun _ _ => true) (fun _ => measurable_const)).congr
    (fun _ _ => by simp [RowEq,RosterEq])

theorem readsCovered {a γ : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (x₀ : (FS L a).carrier) :
    ∀ (r : Rank a), γ ≤ r.1 →
      Reads (CoveredRel (L := L) (γ := γ) (x₀ := x₀) (r := r)) (FS L (r.1 - γ)) := by
  have wf : WellFounded (fun r s : Rank a => r.1 < s.1) :=
    InvImage.wf Subtype.val wellFounded_lt
  intro r
  induction r using wf.induction with
  | h r ih =>
    intro hr
    have hcR : Countable (Iio (r.1 - γ)) :=
      countableOrdinalDown hc ((Ordinal.sub_le_self _ _).trans r.2.le)
    rcases r with ⟨r, hra⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl | ⟨p,e⟩ | hlim
    · have e : γ = 0 := hr.antisymm zero_le
      subst γ
      rw [Ordinal.sub_self]
      exact ⟨fun x => x.1.2,measurable_snd.comp measurable_subtype_coe,fun _ _ => Iff.rfl⟩
    · rw [Order.succ_eq_add_one] at e
      subst r
      let R : Rank a := ⟨p+1,hra⟩
      let P : Rank a := ⟨p,(by simpa only [Order.succ_eq_add_one] using Order.lt_succ p :
        p < p + 1).trans hra⟩
      have ep (n) : childPos L R n = P := Subtype.ext (childSuccRank L p n)
      let get (n) (x : Covered L γ x₀ R) := coveredChildAt L n (ep n) x
      have hg (n) : Measurable (get n) := coveredChildAt_measurable L n (ep n)
      let read (u : Covered L γ x₀ R × ℕ) := get u.2 u.1
      have hm : Measurable read := measurable_from_prod_countable_left hg
      let C (u v : Covered L γ x₀ R × ℕ) := CoveredRel (read u) (read v)
      have hC (x y : Covered L γ x₀ R) : CoveredRel x y ↔ RosterEq C x y :=
        coveredSuccCompare L (zero_le.trans_lt (by simpa only [Order.succ_eq_add_one] using Order.lt_succ p))
          (childSuccTag L p) ep x y
      rcases lt_or_ge p γ with hlt | hge
      · have hγ' : γ = p + 1 := hr.antisymm (by
          simpa only [Order.succ_eq_add_one] using Order.succ_le_of_lt hlt)
        have e' : (p + 1) - γ = 0 := by rw [hγ', Ordinal.sub_self]
        change Reads (CoveredRel (L := L) (γ := γ) (x₀ := x₀) (r := R)) (FS L ((p + 1)-γ))
        rw [e',fs_zero]
        exact (readsRosterOfNat ((coveredOldDictionary L x₀ P hlt).comp read hm)).congr
          (fun x y => (hC x y).symm)
      · have e' : (p + 1) - γ = (p - γ) + 1 := by
          apply Ordinal.sub_eq_of_add_eq
          rw [← add_assoc,Ordinal.add_sub_cancel_of_le hge]
        have hpr : P.1 < R.1 := by simpa only [P,R,Order.succ_eq_add_one] using Order.lt_succ p
        have hP := ih P hpr hge
        let U (A : Code) := Reads (CoveredRel (L := L) (γ := γ) (x₀ := x₀) (r := R)) A
        have hU : U (Jump (FS L (p-γ))) :=
          (readsRoster (hP.comp read hm)).congr (fun x y => (hC x y).symm)
        change U (FS L ((p+1)-γ))
        rw [e',fs_add_one]
        exact hU
    · let R : Rank a := ⟨r,hra⟩
      have hh (n : ℕ) : Reads
          (fun (x y : Covered L γ x₀ R) => CoveredRel (coveredChild L n x) (coveredChild L n y))
          (FS L (r-γ)) := by
        let p := childPos L R n
        have hp : p.1 < R.1 := (children L r).lt hlim.pos n
        have hh : Reads (CoveredRel (L := L) (γ := γ) (x₀ := x₀) (r := p)) (FS L (r-γ)) := by
          rcases lt_or_ge p.1 γ with hl | hl
          · exact (natReadsCantor (coveredOldDictionary L x₀ p hl)).trans
              (by simpa only [fs_zero] using fsMono L _ hcR 0 zero_le)
          · have hf : p.1 - γ ≤ r - γ :=
              Ordinal.sub_le.2 (hp.le.trans (Ordinal.le_add_sub r γ))
            exact (ih p hp hl).trans (fsMono L _ hcR _ hf)
        exact hh.comp (coveredChild L n) (coveredChild_measurable L n)
      exact (readsCountableSame _ (fsAbsorbs L _) _ hh).congr
        (fun x y => (coveredLimitCompare L hlim x y).symm)

theorem readsBankClassRoster {a γ : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (x₀ : (FS L a).carrier) (r : Rank a) (hr : γ ≤ r.1) :
    Reads (fun (x y : BankClass L a γ x₀) => BankRosterEq L a r.1 x.1 y.1)
      (FS L ((r.1 - γ) + 1)) := by
  obtain ⟨e,he⟩ := exists_surjective_nat (List ℕ)
  let R (u : BankClass L a γ x₀ × ℕ) : Covered L γ x₀ r :=
    ⟨(u.1,bankRead L a r.1 u.1.1 (e u.2)),⟨e u.2,(FS L r.1).equiv.refl _⟩⟩
  have hm : Measurable R := by
    apply measurable_from_prod_countable_left
    intro n
    exact (measurable_id.prodMk ((bankRead_measurable L a r.1 (e n)).comp measurable_subtype_coe)).subtype_mk
  have hf : Reads (fun x y => CoveredRel (R x) (R y)) (FS L (r.1 - γ)) :=
    (readsCovered L hc x₀ r hr).comp R hm
  let tag (u : BankClass L a γ x₀ × ℕ) := bankTag L a r.1 (e u.2)
  have ht : NatReads (fun u v => tag u = tag v) :=
    ⟨tag,(measurable_of_countable (fun n => bankTag L a r.1 (e n))).comp measurable_snd,fun _ _ => Iff.rfl⟩
  have htag0 := natReadsCantor ht
  have htag : Reads (fun u v => tag u = tag v) (FS L (r.1-γ)) :=
    htag0.trans (by simpa only [fs_zero] using fsMono L _ (countableOrdinalDown hc
      ((Ordinal.sub_le_self _ _).trans r.2.le)) 0 zero_le)
  have hboth := readsPair _ (fsAbsorbs L _) _ _ htag hf
  rw [fs_add_one]
  refine (readsRoster hboth).congr fun x y => ?_
  change ((∀ n, ∃ m, BankMatches L a r.1 x.1 y.1 (e n) (e m)) ∧
    (∀ m, ∃ n, BankMatches L a r.1 x.1 y.1 (e n) (e m))) ↔ BankRosterEq L a r.1 x.1 y.1
  constructor
  · rintro ⟨h,k⟩
    constructor
    · intro p
      obtain ⟨n,rfl⟩ := he p
      obtain ⟨m,hm⟩ := h n
      exact ⟨e m,hm⟩
    · intro q
      obtain ⟨m,rfl⟩ := he q
      obtain ⟨n,hn⟩ := k m
      exact ⟨e n,hn⟩
  · rintro ⟨h,k⟩
    constructor
    · intro n
      obtain ⟨q,hq⟩ := h (e n)
      obtain ⟨m,rfl⟩ := he q
      exact ⟨m,hq⟩
    · intro m
      obtain ⟨p,hp⟩ := k (e m)
      obtain ⟨n,rfl⟩ := he p
      exact ⟨n,hp⟩

/-- All class upper bounds for the Borel prefix tests of the exact
Friedman--Stanley descendant bank. This is a construction directly on
the source J_a, not an identification with raw diagrams. -/
theorem bankClassUpper {a : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (γ θ : Ordinal.{u}) (hθ : θ ≤ a) (x₀ : (FS L a).carrier) :
    Reads (fun (x y : BankClass L a γ x₀) => BankPrefix L a θ x.1 y.1) (IntervalCode L (θ - γ)) := by
  haveI := hc
  by_cases h : θ ≤ γ
  · rw [Ordinal.sub_eq_zero_iff_le.2 h]
    refine ⟨fun _ => (IntervalCode L 0).point,measurable_const,fun x y => ?_⟩
    have hxy := (bankPrefixEquiv L a γ).trans x.2 ((bankPrefixEquiv L a γ).symm y.2)
    exact ⟨fun _ => (IntervalCode L 0).equiv.refl _,fun _ r hr => hxy r (hr.trans_le h)⟩
  · rw [IntervalCode,ite_eq_right (Ordinal.sub_ne_zero_iff_lt.2 (lt_of_not_ge h))]
    let Earlier := {r : Rank a // γ ≤ r.1 ∧ r.1 < θ}
    have hrel (r : Earlier) : Reads
        (fun (x y : BankClass L a γ x₀) => BankRosterEq L a r.1.1 x.1 y.1) (FS L (θ - γ)) :=
      (readsBankClassRoster L hc x₀ r.1 r.2.1).trans
        (fsMono L _ (countableOrdinalDown hc ((Ordinal.sub_le_self _ _).trans hθ)) _
          (ordinalIntervalSuccLe r.2.1 r.2.2))
    apply (readsCountableSame _ (fsAbsorbs L _) _ hrel).congr
    intro x y
    constructor
    · intro h r hr
      rcases lt_or_ge r.1 γ with hlt | hge
      · exact (bankRosterEquiv L a r.1).trans (x.2 r hlt)
          ((bankRosterEquiv L a r.1).symm (y.2 r hlt))
      · exact h ⟨r,hge,hr⟩
    · intro h r
      exact h r.1 r.2.2

end
end InvariantsUniversality.Chapter4.Interval
