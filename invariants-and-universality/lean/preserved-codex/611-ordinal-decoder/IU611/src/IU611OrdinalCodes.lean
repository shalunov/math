import IU611CountableChoice

/-! A real records the reflexive ordinal order carried on the image of an
injection into ω. Its diagonal records the domain, including the empty
ordinal. Two injections of one ordinal recorded by this real coincide. -/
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
variable {a e g p r n : M.obj}

def Mark (M : Sets.{u}) (p a e n : M.obj) :=
  ∃ i j, M.mem i a ∧ M.mem j a ∧ (i = j ∨ M.mem i j) ∧
    get M (get M p (get M e i)) (get M e j) = n

def Records (M : Sets.{u}) (p a r e : M.obj) :=
  M.Map e a M.omega ∧ M.InjOn e a ∧
    ∀ n, M.mem n M.omega → (get M r n = M.one ↔ Mark M p a e n)

namespace F
def injMap (f a b : Nat) := conj (func f a b) (inj f a)

@[simp] theorem injMapH {s : Nat → M.obj} {i j k : Nat} :
    Formula.holds M.mem s (injMap i j k) ↔ M.Map (s i) (s j) (s k) ∧ M.InjOn (s i) (s j) := by
  rw [injMap,conjH,funcH]
  apply and_congr_right
  intro h
  simp only [inj,allH,impH,memH,edgeH,eqH,push]
  constructor
  · intro hi x y hx hy e
    refine hi x y _ hx hy (h.2 x hx).2 ?_
    rw [e]
    exact (h.2 _ hy).2
  exact fun hi x y _ hx hy he ke =>
    hi x y hx hy ((val (graph h) he).2.symm.trans (val (graph h) ke).2)

def marked (p a e n : Nat) : Formula :=
  ex (ex (conj (.mem 1 (a+2)) (conj (.mem 0 (a+2))
    (conj (disj (.eq 1 0) (.mem 1 0)) (T.eq
      (.app (.app (.var (p+2)) (.app (.var (e+2)) 1)) (.app (.var (e+2)) 0)) (.var (n+2)))))))

@[simp] theorem markedH {s : Nat → M.obj} {i j k l : Nat} :
    Formula.holds M.mem s (marked i j k l) ↔ Mark M (s i) (s j) (s k) (s l) := by
  simp [marked,eval,push,Mark]

def records (p a r e ω one : Nat) : Formula :=
  conj (injMap e a ω) (.all (.imp (.mem 0 (ω+1))
    (iffP (T.eq (.app (.var (r+1)) 0) (.var (one+1))) (marked (p+1) (a+1) (e+1) 0))))
end F

theorem recordExists {B : M.obj} (hb : Space M B) (p : M.obj) (ha : M.AtMost a M.omega) :
    ∃ r, M.mem r B ∧ ∃ e, Records M p a r e := by
  obtain ⟨e,he,hi⟩ := ha
  let P := fun n t => (Mark M p a e n ∧ t = M.one) ∨ (¬ Mark M p a e n ∧ t = M.empty)
  have dp : DefRel M P := by
    refine ⟨disj (conj (marked 2 3 4 1) (.eq 0 5)) (conj (neg (marked 2 3 4 1)) (.eq 0 6)),
      push p (push a (push e (push M.one (env M.empty)))),fun n t => ?_⟩
    simp [P,push,env]
  have ht (n) (_ : M.mem n M.omega) : ∃ v, M.mem v M.omega ∧ P n v := by
    by_cases h : Mark M p a e n
    · exact ⟨_,z.infinity.1.2 _ z.infinity.1.1,Or.inl ⟨h,rfl⟩⟩
    exact ⟨_,z.infinity.1.1,Or.inr ⟨h,rfl⟩⟩
  have hu (n) (_ : M.mem n M.omega) (v w) (_ : M.mem v M.omega) (_ : M.mem w M.omega)
      (h : P n v) (k : P n w) : v = w := by
    rcases h with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases k with ⟨k,rfl⟩|⟨k,rfl⟩
    · rfl
    · exact (k h).elim
    · exact (h k).elim
    rfl
  obtain ⟨r,hr,h⟩ := makeGraph dp ht hu
  refine ⟨_,(hb _).mpr hr,e,he,hi,fun n hn => ?_⟩
  rw [getMap hr hn]
  rcases h _ hn with ⟨k,h'⟩ | ⟨k,h'⟩
  · exact iff_of_true h' k
  exact iff_of_false (fun e' => nonzero M.empty (e'.symm.trans h')) k

theorem getInj {u v b : M.obj} (h : M.Map e a b) (hi : M.InjOn e a)
    (hu : M.mem u a) (hv : M.mem v a) (eq : e ◃ u = e ◃ v) : u = v := by
  rw [getMap h hu,getMap h hv] at eq
  exact hi _ _ hu hv eq

theorem recordTransfer (hp : PairNat M p) (he : Records M p a r e) (hg : Records M p a r g)
    (hx : M.mem x a) (hy : M.mem y a) (h : x = y ∨ M.mem x y) :
    ∃ i j, M.mem i a ∧ M.mem j a ∧ (i = j ∨ M.mem i j) ∧
      g ◃ i = e ◃ x ∧ g ◃ j = e ◃ y := by
  have hω := hp.1 _ _ (getVal he.1 hx) (getVal he.1 hy)
  have heq := (he.2.2 _ hω).mpr ⟨_,_,hx,hy,h,rfl⟩
  obtain ⟨i,j,hi,hj,k,eq⟩ := (hg.2.2 _ hω).mp heq
  exact ⟨i,j,hi,hj,k,hp.2 _ _ _ _ (getVal hg.1 hi) (getVal hg.1 hj)
    (getVal he.1 hx) (getVal he.1 hy) eq⟩

theorem recordsUnique (hp : PairNat M p) (ha : M.Ordinal a)
    (he : Records M p a r e) (hg : Records M p a r g) : e = g := by
  apply streamEq he.1 hg.1
  intro x hx
  apply Classical.byContradiction
  intro h
  have dp : DefPred M (fun i => e ◃ i ≠ g ◃ i) :=
    ⟨neg (T.eq (.app 1 0) (.app 2 0)),push e (env g),fun _ => by simp [eval,push,env]⟩
  obtain ⟨i,hi,k,hm⟩ := minimal dp hx h
  obtain ⟨j,_,hj,_,_,hji,_⟩ := recordTransfer hp he hg hi hi (.inl rfl)
  rcases ha.2.2 _ _ hi hj with rfl|ij|ji
  · exact k hji.symm
  · obtain ⟨s,t,hs,ht,st,si,tj⟩ := recordTransfer hp hg he hi hj (.inr ij)
    have ti := getInj he.1 he.2.1 ht hi (tj.trans hji)
    subst t
    rcases st with rfl|st
    · exact k si
    have eq := Classical.byContradiction (hm s hs st)
    exact k (by rw [getInj hg.1 hg.2.1 hs hi (eq.symm.trans si)] at si;exact si)
  have eq := Classical.byContradiction (hm j hj ji)
  exact k (by rw [getInj he.1 he.2.1 hj hi (eq.trans hji)] at hji;exact hji.symm)

theorem selectedRecords (ad : AD M) (p : M.obj) (ha : M.sub a M.omegaOne)
    (hd : M.Map f a M.omega) (hi : M.InjOn f a) :
    ∃ s, ∀ x, M.mem x a → ∃ e, Records M p x (s ◃ (f ◃ x)) e := by
  obtain ⟨B,hb⟩ := powerMaps M.omega M.omega
  let P := fun n t => ∀ x, M.mem x a → f ◃ x = n → ∃ e, Records M p x t e
  have dp : DefRel M P := by
    refine ⟨.all (.imp (.mem 0 3) (.imp (T.eq (.app 4 0) 2) (ex (records 6 1 2 0 7 8)))),
      push a (push f (push p (push M.omega (env M.one)))),fun n t => ?_⟩
    simp [P,records,Records,eval,push,env,and_assoc]
  have ht (n) (_ : M.mem n M.omega) : ∃ t, M.mem t B ∧ P n t := by
    by_cases h : ∃ i, M.mem i a ∧ f ◃ i = n
    · obtain ⟨i,hi',rfl⟩ := h
      obtain ⟨r,hr,he⟩ := recordExists hb p (((z.omegaOne_spec _).mp (ha _ hi')).2)
      exact ⟨r,hr,fun x hx e => by rw [getInj hd hi hx hi' e];exact he⟩
    obtain ⟨x,hx⟩ := zeroStream hb
    exact ⟨x,hx,fun i hi' h' => (h ⟨_,hi',h'⟩).elim⟩
  obtain ⟨s,_,hs⟩ := countableChoice ad hb dp ht
  exact ⟨s,fun x hx => hs _ (getVal hd hx) x hx rfl⟩

end IU611
