import IU611RankExistence

/-! Max-then-lex order on the internal square of ω₁. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

local infixl:80 " ◃ " => get M
open F T
variable {B f x y : M.obj}
variable {a r d g t e i j : M.obj}

def Key (M : Sets.{u}) (x m i j : M.obj) :=
  x = M.ordered i j ∧ M.mem m M.omegaOne ∧ M.mem i M.omegaOne ∧ M.mem j M.omegaOne ∧
    ((M.mem i j ∧ m = j) ∨ (¬ M.mem i j ∧ m = i))

def PairDomain (M : Sets.{u}) (d : M.obj) :=
  ∀ x, M.mem x d ↔ ∃ m i j, Key M x m i j

def Lt3 (M : Sets.{u}) (m i j n k l : M.obj) :=
  M.mem m n ∨ (m = n ∧ (M.mem i k ∨ (i = k ∧ M.mem j l)))

def Before (M : Sets.{u}) (x y : M.obj) :=
  ∃ m i j n k l, Key M x m i j ∧ Key M y n k l ∧ Lt3 M m i j n k l

def PairOrder (M : Sets.{u}) (d r : M.obj) :=
  Square M r d ∧ ∀ x y, M.mem x d → M.mem y d → (M.atPair r x y ↔ Before M x y)

namespace F
def key (x m i j w : Nat) :=
  conj (op x i j) (conj (.mem m w) (conj (.mem i w) (conj (.mem j w)
    (disj (conj (.mem i j) (.eq m j)) (conj (neg (.mem i j)) (.eq m i))))))

@[simp] theorem keyH {s : Nat → M.obj} {u v i j w : Nat} :
    Formula.holds M.mem s (key u v i j w) ↔
      (s u = M.ordered (s i) (s j) ∧ M.mem (s v) (s w) ∧ M.mem (s i) (s w) ∧
       M.mem (s j) (s w) ∧ ((M.mem (s i) (s j) ∧ s v = s j) ∨
         (¬ M.mem (s i) (s j) ∧ s v = s i))) := by
  simp [key]
end F

variable {m n k l : M.obj}

omit z in
theorem keyExists (hi : M.mem i M.omegaOne) (hj : M.mem j M.omegaOne) :
    ∃ m, Key M (M.ordered i j) m i j := by
  by_cases h : M.mem i j
  · exact ⟨j,rfl,hj,hi,hj,.inl ⟨h,rfl⟩⟩
  exact ⟨i,rfl,hi,hi,hj,.inr ⟨h,rfl⟩⟩

theorem keyUnique (h : Key M x m i j) (k' : Key M x n k l) :
    m = n ∧ i = k ∧ j = l := by
  obtain ⟨rfl,rfl⟩ := orderedEq.mp (h.1.symm.trans k'.1)
  exact ⟨by
    rcases h.2.2.2.2 with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases k'.2.2.2.2 with ⟨k,rfl⟩|⟨k,rfl⟩
    · rfl
    · exact (k h).elim
    · exact (h k).elim
    rfl,rfl,rfl⟩

theorem orderExists (M : Sets.{u}) [Z : ZF M] :
    ∃ d r, PairDomain M d ∧ PairOrder M d r := by
  obtain ⟨d,hd⟩ := Z.separation (ex (ex (ex (key 3 2 1 0 4)))) (env M.omegaOne)
    (rect M M.omegaOne M.omegaOne)
  have spec : PairDomain M d := by
    intro t
    rw [hd]
    simp [Key,push,env]
    rintro m i j rfl _ hi hj _
    exact rectMem hi hj
  have db : DefRel M (Before M) := by
    let lex := disj (.mem 5 2) (conj (.eq 5 2)
      (disj (.mem 4 1) (conj (.eq 4 1) (.mem 3 0))))
    refine ⟨ex (ex (ex (ex (ex (ex (conj (key 7 5 4 3 8)
      (conj (key 6 2 1 0 8) lex))))))),env M.omegaOne,fun x y => ?_⟩
    simp [Before,Key,Lt3,lex,push,env]
  obtain ⟨r,hr,k⟩ := binarySet d db
  exact ⟨d,r,spec,hr,k⟩

theorem orderAt (hd : PairDomain M d) (hr : PairOrder M d r)
    (hx : Key M x m i j) (hy : Key M y n k l) :
    M.atPair r x y ↔ Lt3 M m i j n k l := by
  rw [hr.2 x y ((hd _).mpr ⟨_,_,_,hx⟩) ((hd _).mpr ⟨_,_,_,hy⟩)]
  constructor
  · rintro ⟨_,_,_,_,_,_,h,k',e'⟩
    obtain ⟨rfl,rfl,rfl⟩ := keyUnique hx h
    obtain ⟨rfl,rfl,rfl⟩ := keyUnique hy k'
    exact e'
  exact fun h => ⟨_,_,_,_,_,_,hx,hy,h⟩

theorem ordLt {a b c : M.obj} (h : M.mem a b) (k : M.mem b c) (hc : M.mem c M.omegaOne) :
    M.mem a c := ((z.omegaOne_spec _).mp hc).1.1 _ k _ h

theorem keyMinimal {b : M.obj} (hd : PairDomain M d) (sub : M.sub b d)
    (ne : b ≠ M.empty) :
    ∃ m i j, M.mem (M.ordered i j) b ∧ Key M (M.ordered i j) m i j ∧
      ∀ y n k l, M.mem y b → Key M y n k l → ¬ Lt3 M n k l m i j := by
  obtain ⟨x,hx,_⟩ := z.foundation b ne
  obtain ⟨m,i,j,h⟩ := (hd _).mp (sub x hx)
  let P := fun n => ∃ y k l, M.mem y b ∧ Key M y n k l
  have dp : DefPred M P := by
    refine ⟨ex (ex (ex (conj (.mem 2 4) (key 2 3 1 0 5)))),push b (env M.omegaOne),
      fun n => ?_⟩
    simp [Key,P,push,env]
  obtain ⟨u,_,⟨y,k,l,hy,h'⟩,mu⟩ := minimal dp h.2.1 ⟨x,i,j,hx,h⟩
  let Q := fun v => ∃ t s, M.mem t b ∧ Key M t u v s
  have dq : DefPred M Q := by
    refine ⟨ex (ex (conj (.mem 1 3) (key 1 4 2 0 5))),push b (push u (env M.omegaOne)),
      fun v => ?_⟩
    simp [Key,Q,push,env]
  obtain ⟨v,_,⟨t,s,ht,h''⟩,mv⟩ := minimal dq h'.2.2.1 ⟨y,l,hy,h'⟩
  let R := fun w => ∃ t, M.mem t b ∧ Key M t u v w
  have dr : DefPred M R := by
    refine ⟨ex (conj (.mem 0 2) (key 0 3 4 1 5)),push b (push u (push v (env M.omegaOne))),
      fun w => ?_⟩
    simp [Key,R,push,env]
  obtain ⟨w,_,⟨t',ht',h'''⟩,mw⟩ := minimal dr h''.2.2.2.1 ⟨t,ht,h''⟩
  have e := h'''.1
  subst t'
  refine ⟨u,v,w,ht',h''',?_⟩
  rintro y n i j hy hn (k | ⟨rfl,k | ⟨rfl,k⟩⟩)
  · exact mu _ hn.2.1 k ⟨y,i,j,hy,hn⟩
  · exact mv _ hn.2.2.1 k ⟨y,j,hy,hn⟩
  exact mw _ hn.2.2.2.1 k ⟨y,hy,hn⟩

theorem maxLexWellOrder (hd : PairDomain M d) (hr : PairOrder M d r) : WellOrder M r d := by
  refine ⟨hr.1,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨m,i,j,h⟩ := (hd _).mp hx
    rw [orderAt hd hr h h]
    rintro (e|⟨_,e|⟨_,e⟩⟩) <;> exact irreflexive _ e
  · intro x y t hx hy ht
    obtain ⟨m,i,j,h⟩ := (hd _).mp hx
    obtain ⟨n,k,l,g⟩ := (hd _).mp hy
    obtain ⟨u,v,w,q⟩ := (hd _).mp ht
    rw [orderAt hd hr h g,orderAt hd hr g q,orderAt hd hr h q]
    rintro (a | ⟨rfl,a | ⟨rfl,a⟩⟩) (b | ⟨rfl,b | ⟨rfl,b⟩⟩)
    · exact .inl (ordLt a b q.2.1)
    · exact .inl a
    · exact .inl a
    · exact .inl b
    · exact .inr ⟨rfl,.inl (ordLt a b q.2.2.1)⟩
    · exact .inr ⟨rfl,.inl a⟩
    · exact .inl b
    · exact .inr ⟨rfl,.inl b⟩
    exact .inr ⟨rfl,.inr ⟨rfl,ordLt a b q.2.2.2.1⟩⟩
  · intro x y hx hy
    obtain ⟨m,i,j,h⟩ := (hd _).mp hx
    obtain ⟨n,k,l,g⟩ := (hd _).mp hy
    rw [orderAt hd hr h g,orderAt hd hr g h]
    have cmp := (omegaOneOrdinal M).2.2
    rcases cmp m n h.2.1 g.2.1 with rfl | a | a
    · rcases cmp i k h.2.2.1 g.2.2.1 with rfl | b | b
      · rcases cmp j l h.2.2.2.1 g.2.2.2.1 with rfl | c | c
        · exact .inl (h.1.trans g.1.symm)
        · exact .inr (.inl (.inr ⟨rfl,.inr ⟨rfl,c⟩⟩))
        exact .inr (.inr (.inr ⟨rfl,.inr ⟨rfl,c⟩⟩))
      · exact .inr (.inl (.inr ⟨rfl,.inl b⟩))
      exact .inr (.inr (.inr ⟨rfl,.inl b⟩))
    · exact .inr (.inl (.inl a))
    exact .inr (.inr (.inl a))
  intro b sub ne
  obtain ⟨m,i,j,hx,h,hm⟩ := keyMinimal hd sub ne
  refine ⟨_,hx,fun y hy => ?_⟩
  obtain ⟨n,k,l,g⟩ := (hd _).mp (sub y hy)
  rw [orderAt hd hr g h]
  exact hm y n k l hy g

end IU611
