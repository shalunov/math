import AbacusWord824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
open IU16410
namespace Brief824.Abacus
universe u
variable {M : Sets.{u}}
/-- Column k is a stack of tally marks. The first empty square is v. -/
def height (M : Sets.{u}) (D k v : M.obj) :=
  nat M v ∧ ∀ b, nat M b → (M.atPair D k b ↔ M.mem b v)
def store (M : Sets.{u}) (D : M.obj) :=
  (∀ t, M.mem t D → ∃ a b, nat M a ∧ nat M b ∧ t = M.ordered a b) ∧
    ∀ k, nat M k → ∃ v, height M D k v
def mirrors (M : Sets.{u}) (D f : M.obj) :=
  ∀ k, nat M k → height M D k (M.app f k)
def pure (M : Sets.{u}) (D : M.obj) :=
  ∀ t, M.mem t D → ∃ a b, nat M a ∧ nat M b ∧ t = M.ordered a b
variable (h : ZF M)
include h
open Syntax

theorem same_height {D k a b : M.obj} (a' : height M D k a) (b' : height M D k b) : a = b := by
  apply h.ext
  intro x
  exact ⟨fun xa => (b'.2 _ (h.lt_nat a'.1 xa)).mp ((a'.2 _ (h.lt_nat a'.1 xa)).mpr xa),
         fun xb => (a'.2 _ (h.lt_nat b'.1 xb)).mp ((b'.2 _ (h.lt_nat b'.1 xb)).mpr xb)⟩

theorem same_store {D E f : M.obj} (p : pure M D) (q : pure M E)
    (u : mirrors M D f) (v : mirrors M E f) : D = E := by
  apply h.ext
  intro t
  constructor
  · intro ht
    obtain ⟨a,b,ha,hb,rfl⟩ := p _ ht
    exact ((v _ ha).2 _ hb).mpr (((u _ ha).2 _ hb).mp ht)
  · intro ht
    obtain ⟨a,b,ha,hb,rfl⟩ := q _ ht
    exact ((u _ ha).2 _ hb).mpr (((v _ ha).2 _ hb).mp ht)

theorem build {f : M.obj} (mf : regVec M f) :
    ∃ D, M.mem D (vectors M) ∧ pure M D ∧ mirrors M D f := by
  let body := someQ (someQ (someQ (both (ord 3 2 1)
    (both (.mem 2 4) (both (cell 5 2 0) (.mem 1 0))))))
  let s := push M.omega (fun _ => f)
  obtain ⟨D,hd⟩ := h.separation body s (M.power (M.power M.omega))
  have spec : ∀ t, body.holds M.mem (push t s) ↔
      ∃ a b v, t = M.ordered a b ∧ nat M a ∧ M.atPair f a v ∧ M.mem b v := by
    intro t
    simp only [body,s,some_ok,both_ok,ord_ok _ h,mem_ok,cell_ok _ h,push,nat]
  refine ⟨D,(h.power_spec ..).mpr (fun _ e => ((hd _).mp e).1),?_,?_⟩
  · intro t ht
    obtain ⟨a,b,v,rfl,ha,c,mb⟩ := (spec t).mp ((hd _).mp ht).2
    have nv := (h.fmap mf c).2 ▸ (mf.2 a ha).1
    exact ⟨a,b,ha,h.lt_nat nv mb,rfl⟩
  · intro k nk
    refine ⟨(mf.2 _ nk).1,fun b nb => ?_⟩
    unfold Sets.atPair
    rw [hd,spec]
    constructor
    · rintro ⟨_,a,y,v,e,_,c,m⟩
      obtain ⟨rfl,rfl⟩ := h.ordered_inj e
      rw [(h.fmap mf c).2]
      exact m
    · exact fun m => ⟨h.ordered_in nk nb,k,b,_,rfl,nk,(mf.2 _ nk).2,m⟩

theorem read {D : M.obj} (d : store M D) :
    ∃ f, regVec M f ∧ mirrors M D f := by
  let q := both (.mem 0 3) (.all (.imp (.mem 0 4) (equiv (cell 5 3 0) (.mem 0 1))))
  refine h.tabulate (height M D) q (push M.omega fun _ => D) ?_ ?_
  · intro k _ v t
    simp only [q, both_ok,mem_ok,all_ok,imp_ok,equiv_ok,cell_ok _ h,push,height,nat]
  · intro k nk
    obtain ⟨v,hv⟩ := d.2 _ nk
    exact ⟨v,hv.1,hv,fun _ e => same_height h e hv⟩

omit h in
theorem all_mirrors {D f : M.obj} (p : pure M D) (e : mirrors M D f) : store M D :=
  ⟨p,fun _ nk => ⟨_,e _ nk⟩⟩

/- First-order expressions for simultaneous translation of an arbitrary
internal computation, including histories of nonstandard finite length. -/
namespace F
def pureF (w D : Nat) : Formula :=
  .all (.imp (.mem 0 (D+1)) (someQ (someQ
    (both (.mem 1 (w+3)) (both (.mem 0 (w+3)) (ord 2 1 0))))))
def ht (w D k v : Nat) :=
  both (.mem v w) (.all (.imp (.mem 0 (w+1))
    (equiv (cell (D+1) (k+1) 0) (.mem 0 (v+1)))))
def mir (w D f : Nat) : Formula :=
  .all (.imp (.mem 0 (w+1)) (someQ (both (cell (f+2) 1 0) (ht (w+2) (D+2) 1 0))))
variable (s : Nat → M.obj)
theorem pure_ok (w D : Nat) (hw : s w = M.omega) :
    (pureF w D).holds M.mem s ↔ pure M (s D) := by
  simp only [pureF,all_ok,imp_ok,some_ok,both_ok,mem_ok,ord_ok _ h,push,hw,pure,nat]
theorem ht_ok (w D k v : Nat) (hw : s w = M.omega) :
    (ht w D k v).holds M.mem s ↔ height M (s D) (s k) (s v) := by
  simp only [ht,both_ok,mem_ok,all_ok,imp_ok,equiv_ok,cell_ok _ h,push,hw,height,nat]
theorem mir_ok (w D f : Nat) (hw : s w = M.omega) (mf : regVec M (s f)) :
    (mir w D f).holds M.mem s ↔ mirrors M (s D) (s f) := by
  rw [mir,all_ok]
  apply forall_congr'
  intro k
  rw [imp_ok,mem_ok]
  simp only [push,hw]
  apply imp_congr_right
  intro nk
  rw [some_ok]
  have e : ∀ v, (both (cell (f+2) 1 0) (ht (w+2) (D+2) 1 0)).holds M.mem
      (push v (push k s)) ↔ M.app (s f) k = v ∧ height M (s D) k v := by
    intro v
    rw [both_ok,cell_ok _ h,ht_ok h (push v (push k s)) (w+2) _ _ _ hw]
    exact and_congr (h.cell_app mf nk v) Iff.rfl
  simp only [e,exists_eq_left']
end F
end Brief824.Abacus
