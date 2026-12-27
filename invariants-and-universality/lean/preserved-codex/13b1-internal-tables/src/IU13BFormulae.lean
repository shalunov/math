import IU13BProduction

/-! Scoped definitions in the actual IUActualGroundForcing language.
Evaluation below always uses Formula.Realize, including on open formulas. -/
noncomputable section
namespace IU13B.Arith
open IUActualGroundForcing IU13B.First.Ground ZFSet
open IUActualGroundForcing.Membership

structure Ground where
  M : Z
  P : InternalForcing M
  B : ModelsGround M
  U : SequenceFragment M

theorem Ground.nat (s : Ground) (i : ℕ) : digit i ∈ s.M :=
  s.P.down s.U.omega_mem (mem_omegaSet i)

structure Env (s : Ground) (X : Type*) where
  n : ℕ
  v : X → List Z
  len : ∀ x, (v x).length = n
  zero : ℕ
  zero_lt : zero < n
  zero_eq : ∀ x, (v x)[zero]? = some (digit 0)
  om : ℕ
  om_lt : om < n
  om_eq : ∀ x, (v x)[om]? = some omegaSet

variable {s : Ground} {X : Type*} {Γ : Env s X}

def Env.add {α : Type*} (g : Env s X) (e : α → Z) : Env s (X × α) where
  n := g.n + 1
  v a := e a.2 :: g.v a.1
  len a := by simp [g.len]
  zero := g.zero + 1
  zero_lt := Nat.succ_lt_succ g.zero_lt
  zero_eq a := g.zero_eq a.1
  om := g.om + 1
  om_lt := Nat.succ_lt_succ g.om_lt
  om_eq a := g.om_eq a.1

abbrev Env.num (g : Env s X) := g.add digit
abbrev Env.obj (g : Env s X) := g.add (fun z : ↥s.M => z.val)

def lift : Membership.Term → Membership.Term
  | .var n => .var (n+1)
  | .pair a b => .pair (lift a) (lift b)

theorem lift_ok (t : Membership.Term) (n : ℕ) :
    (lift t).Scoped (n+1) = t.Scoped n := by
  induction t with
  | var i => simp [lift,Membership.Term.Scoped]
  | pair x y a b => simp [lift,Membership.Term.Scoped,a,b]

theorem lift_eq (t : Membership.Term) (M : Z) (v : List Z) (x z : Z) :
    (lift t).Denotes M (x :: v) z ↔ t.Denotes M v z := by
  induction t generalizing z with
  | var => rfl
  | pair a b i j => simp only [lift,Membership.Term.Denotes,i,j]

def T (g : Env s X) (x : X → Z) : Prop :=
  ∃ t : Membership.Term, t.Scoped g.n ∧ ∀ a, x a ∈ s.M ∧
    ∀ z ∈ s.M, t.Denotes s.M (g.v a) z ↔ z = x a

def N (g : Env s X) (x : X → ℕ) : Prop := T g (fun a => digit (x a))

def D (g : Env s X) (p : X → Prop) : Prop :=
  ∃ φ : Formula, φ.Scoped g.n ∧ ∀ a, φ.Realize s.M (g.v a) ↔ p a

variable {x y : X → Z} {a b : X → ℕ} {p q : X → Prop}

theorem T.up (h : T Γ x) {α : Type*} (e : α → Z) :
    T (Γ.add e) (fun w => x w.1) := by
  obtain ⟨t,ht,k⟩ := h
  exact ⟨lift t,(lift_ok t Γ.n).symm ▸ ht, fun w =>
    ⟨(k _).1,fun z hz => (lift_eq _ _ _ _ _).trans ((k w.1).2 _ hz)⟩⟩

theorem T.n (h : T Γ x) : T Γ.num (fun w => x w.1) := h.up _
theorem T.o (h : T Γ x) : T Γ.obj (fun w => x w.1) := h.up _
theorem N.n (h : N Γ a) : N Γ.num (fun w => a w.1) := T.n h
theorem N.o (h : N Γ a) : N Γ.obj (fun w => a w.1) := T.o h
theorem N.t (h : N Γ a) : T Γ (fun w => digit (a w)) := h

theorem variable_at (j : ℕ) (hj : j < Γ.n) (m : ∀ w, x w ∈ s.M)
    (k : ∀ w, (Γ.v w)[j]? = some (x w)) : T Γ x := by
  refine ⟨.var j,decide_eq_true hj,fun w => ⟨m w,fun z _ => ?_⟩⟩
  rw [Membership.Term.Denotes,k,Option.some.injEq,eq_comm]

theorem lastN (g : Env s X) : N g.num (fun w => w.2) :=
  variable_at 0 (Nat.zero_lt_succ _) (fun w => s.nat w.2) (fun _ => rfl)
theorem lastO (g : Env s X) : T g.obj (fun w => w.2.val) :=
  variable_at 0 (Nat.zero_lt_succ _) (fun w => w.2.property) (fun _ => rfl)
theorem zero (g : Env s X) : N g (fun _ => 0) :=
  variable_at g.zero g.zero_lt (fun _ => s.nat 0) g.zero_eq
theorem om (g : Env s X) : T g (fun _ => omegaSet) :=
  variable_at g.om g.om_lt (fun _ => s.U.omega_mem) g.om_eq

theorem T.pair (h : T Γ x) (k : T Γ y) : T Γ (fun w => ZFSet.pair (x w) (y w)) := by
  obtain ⟨t,u,v⟩ := h
  obtain ⟨t',u',v'⟩ := k
  refine ⟨.pair t t',Bool.and_eq_true_iff.mpr ⟨u,u'⟩,fun w =>
    ⟨(s.B.checkFragment s.P).pair (v w).1 (v' w).1,fun z hz => ?_⟩⟩
  rw [Membership.Term.Denotes,← BaseFormula.ordered_iff s.P hz]
  constructor
  · rintro ⟨a,ha,b,hb,l,r,d⟩
    rwa [← ((v w).2 a ha).mp l,← ((v' w).2 b hb).mp r]
  · exact fun d => ⟨_,(v w).1,_,(v' w).1,((v w).2 _ (v w).1).mpr rfl,
      ((v' w).2 _ (v' w).1).mpr rfl,d⟩

theorem T.eq (h : T Γ x) (k : T Γ y) : D Γ (fun w => x w = y w) := by
  obtain ⟨t,u,v⟩ := h
  obtain ⟨t',u',v'⟩ := k
  refine ⟨.eq t t',Bool.and_eq_true_iff.mpr ⟨u,u'⟩,fun w => ?_⟩
  rw [Formula.Realize]
  constructor
  · rintro ⟨a,ha,b,hb,l,r,d⟩
    rwa [← ((v w).2 a ha).mp l,← ((v' w).2 b hb).mp r]
  · exact fun d => ⟨_,(v w).1,_,(v' w).1,((v w).2 _ (v w).1).mpr rfl,
      ((v' w).2 _ (v' w).1).mpr rfl,d⟩

theorem T.mem (h : T Γ x) (k : T Γ y) : D Γ (fun w => x w ∈ y w) := by
  obtain ⟨t,u,v⟩ := h
  obtain ⟨t',u',v'⟩ := k
  refine ⟨.mem t t',Bool.and_eq_true_iff.mpr ⟨u,u'⟩,fun w => ?_⟩
  rw [Formula.Realize]
  constructor
  · rintro ⟨a,ha,b,hb,l,r,d⟩
    rwa [← ((v w).2 a ha).mp l,← ((v' w).2 b hb).mp r]
  · exact fun d => ⟨_,(v w).1,_,(v' w).1,((v w).2 _ (v w).1).mpr rfl,
      ((v' w).2 _ (v' w).1).mpr rfl,d⟩

theorem D.congr (h : D Γ p) (e : ∀ w, p w ↔ q w) : D Γ q := by
  obtain ⟨t,u,v⟩ := h
  exact ⟨t,u,fun w => (v w).trans (e w)⟩

theorem N.eq (h : N Γ a) (k : N Γ b) : D Γ (fun w => a w = b w) :=
  (h.t.eq k.t).congr fun _ => digit_inj.eq_iff

theorem N.lt (h : N Γ a) (k : N Γ b) : D Γ (fun w => a w < b w) :=
  (h.t.mem k.t).congr fun _ => by simp [digit]

theorem D.not (h : D Γ p) : D Γ (fun w => ¬ p w) := by
  obtain ⟨t,u,v⟩ := h
  exact ⟨.neg t,u,fun w => by rw [Formula.Realize,v]⟩

theorem D.and (h : D Γ p) (k : D Γ q) : D Γ (fun w => p w ∧ q w) := by
  obtain ⟨t,u,v⟩ := h
  obtain ⟨a,b,c⟩ := k
  exact ⟨.conj t a,Bool.and_eq_true_iff.mpr ⟨u,b⟩,fun w => by rw [Formula.Realize,v,c]⟩

theorem D.or (h : D Γ p) (k : D Γ q) : D Γ (fun w => p w ∨ q w) := by
  obtain ⟨t,u,v⟩ := h
  obtain ⟨a,b,c⟩ := k
  exact ⟨.disj t a,Bool.and_eq_true_iff.mpr ⟨u,b⟩,fun w => by rw [Formula.Realize,v,c]⟩

theorem D.imp (h : D Γ p) (k : D Γ q) : D Γ (fun w => p w → q w) := by
  obtain ⟨t,u,v⟩ := h
  obtain ⟨a,b,c⟩ := k
  exact ⟨.imp t a,Bool.and_eq_true_iff.mpr ⟨u,b⟩,fun w => by rw [Formula.Realize,v,c]⟩

theorem D.iff (h : D Γ p) (k : D Γ q) : D Γ (fun w => p w ↔ q w) := by
  obtain ⟨t,u,v⟩ := h
  obtain ⟨a,b,c⟩ := k
  exact ⟨.iff t a,Bool.and_eq_true_iff.mpr ⟨u,b⟩,fun w => by rw [Formula.Realize,v,c]⟩

theorem exN {r : X → ℕ → Prop} (h : D Γ.num (fun w => r w.1 w.2)) :
    D Γ (fun w => ∃ i, r w i) := by
  obtain ⟨t,u,v⟩ := h
  obtain ⟨a,b,c⟩ := om Γ
  refine ⟨.bex a t,Bool.and_eq_true_iff.mpr ⟨b,u⟩,fun w => ?_⟩
  rw [Formula.Realize]
  constructor
  · rintro ⟨z,hz,l,i,_,hi,k⟩
    obtain rfl : z = omegaSet := ((c w).2 z hz).mp l
    obtain ⟨j,rfl⟩ := mem_range.mp hi
    exact ⟨_,(v (w,j)).mp k⟩
  · rintro ⟨j,k⟩
    exact ⟨_,(c w).1,((c w).2 _ (c w).1).mpr rfl,_,s.nat j,mem_omegaSet j,(v (w,j)).mpr k⟩

theorem allN {r : X → ℕ → Prop} (h : D Γ.num (fun w => r w.1 w.2)) :
    D Γ (fun w => ∀ i, r w i) :=
  (exN (r := fun w i => ¬r w i) h.not).not.congr fun w => by simp

theorem exO {r : X → ↥s.M → Prop} (h : D Γ.obj (fun w => r w.1 w.2)) :
    D Γ (fun w => ∃ i, r w i) := by
  obtain ⟨t,u,v⟩ := h
  refine ⟨.ex t,u,fun w => ?_⟩
  rw [Formula.Realize]
  exact ⟨fun ⟨z,hz,k⟩ => ⟨_,(v (w,⟨z,hz⟩)).mp k⟩,
    fun ⟨z,k⟩ => ⟨_,z.property,(v (w,z)).mpr k⟩⟩

theorem allO {r : X → ↥s.M → Prop} (h : D Γ.obj (fun w => r w.1 w.2)) :
    D Γ (fun w => ∀ i, r w i) :=
  (exO (r := fun w i => ¬r w i) h.not).not.congr fun w => by simp

theorem N.succ (h : N Γ a) (k : N Γ b) : D Γ (fun w => (a w).succ = b w) := by
  refine D.congr (q := fun w => (a w).succ = b w)
    ((h.lt k).and (allN (Γ := Γ) (r := fun w j => j < b w → ¬ a w < j)
      (((lastN Γ).lt k.n).imp (h.n.lt (lastN Γ)).not))) ?_
  intro w
  constructor
  · rintro ⟨u,v⟩
    exact le_antisymm u (le_of_not_gt fun l => v _ l (Nat.lt_succ_self _))
  · intro e
    rw [← e]
    exact ⟨Nat.lt_succ_self _,fun _ u => not_lt.mpr (Nat.le_of_lt_succ u)⟩

end IU13B.Arith
