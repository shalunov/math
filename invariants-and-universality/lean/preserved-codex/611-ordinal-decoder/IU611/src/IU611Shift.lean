import IU611Fixed

/-! Pairing two plays against one strategy. -/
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

theorem succEq {a b : M.obj} (ha : M.mem a M.omega) (hb : M.mem b M.omega)
    (e : M.succ a = M.succ b) : a = b := by
  rcases (omegaOrdinal M).2.2 a b ha hb with h | h | h
  · exact h
  · have hh : M.mem b (M.succ a) := e.symm ▸ succMem.mpr (Or.inr rfl)
    rcases succMem.mp hh with k | rfl
    · exact (irreflexive _ ((natOrdinal hb).1 _ h _ k)).elim
    exact rfl
  have hh : M.mem a (M.succ b) := e ▸ succMem.mpr (Or.inr rfl)
  rcases succMem.mp hh with k | rfl
  · exact (irreflexive _ ((natOrdinal ha).1 _ h _ k)).elim
  exact rfl

theorem nonzero (a : M.obj) : M.succ a ≠ M.empty := fun e =>
  z.empty_spec a (e ▸ (succMem.mpr (Or.inr rfl) : M.mem a (M.succ a)))

theorem tailB (hb : Space M B) (hx : M.mem x B) :
    ∃ u, M.mem u B ∧ ∀ i, M.mem i M.omega → u ◃ i = x ◃ (M.succ i) := by
  have h : DefRel M (fun i y => y = x ◃ (M.succ i)) :=
    ⟨T.eq 0 (.app 2 (.succ 1)),env x,fun i y => by simp [push,eval,env]⟩
  obtain ⟨u,hu,k⟩ := makeGraph (a := M.omega) (b := M.omega) h
    (fun i hi => ⟨_,natVal hb hx (z.infinity.1.2 i hi),rfl⟩)
    (fun _ _ _ _ _ _ he he' => he.trans he'.symm)
  exact ⟨_,(hb _).mpr hu,fun i hi => (getMap hu hi).trans (k i hi)⟩

theorem consB {a : M.obj} (hb : Space M B) (ha : M.mem a M.omega) (hx : M.mem x B) :
    ∃ y, M.mem y B ∧ y ◃ M.empty = a ∧ ∀ i, M.mem i M.omega → y ◃ (M.succ i) = x ◃ i := by
  let P := fun (n v : M.obj) => (n = M.empty ∧ v = a) ∨
    ∃ i, M.mem i M.omega ∧ n = M.succ i ∧ v = x ◃ i
  have dp : DefRel M P := by
    refine ⟨disj (conj (blank 1) (.eq 0 2)) (ex (conj (.mem 0 4)
      (conj (next 2 0) (T.eq 1 (.app 5 0))))),push a (push M.omega (env x)),fun n v => ?_⟩
    simp [P,push,eval,env]
  have ht (n) (hn : M.mem n M.omega) : ∃ v, M.mem v M.omega ∧ P n v := by
    rcases pred hn with rfl | ⟨i,hi,rfl⟩
    · exact ⟨_,ha,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,natVal hb hx hi,Or.inr ⟨i,hi,rfl,rfl⟩⟩
  have hu (n) (_ : M.mem n M.omega) (v w) (_ : M.mem v M.omega) (_ : M.mem w M.omega)
      (h : P n v) (k : P n w) : v = w := by
    rcases h with ⟨rfl,rfl⟩ | ⟨i,hi,rfl,rfl⟩ <;> rcases k with ⟨e,rfl⟩ | ⟨j,hj,e,rfl⟩
    · rfl
    · exact (nonzero _ e.symm).elim
    · exact (nonzero _ e).elim
    rw [succEq hi hj e]
  obtain ⟨y,hy,h⟩ := makeGraph dp ht hu
  have valY (i) (hi : M.mem i M.omega) (v) (hv : M.mem v M.omega) (k : P i v) : y ◃ i = v :=
    (getMap hy hi).trans (hu i hi _ _ (hy.2 i hi).1 hv (h i hi) k)
  exact ⟨_,(hb _).mpr hy,valY _ z.infinity.1.1 _ ha (Or.inl ⟨rfl,rfl⟩),
    fun i hi => valY _ (z.infinity.1.2 _ hi) _ (natVal hb hx hi) (Or.inr ⟨i,hi,rfl,rfl⟩)⟩

theorem causalAt {first : Bool} (hb : Space M B) (hf : M.Map f B B)
    (hs : Causal M B f first) {n : M.obj} (hn : M.mem n M.omega)
    (hx : M.mem x B) (hy : M.mem y B)
    (h : Agree M (if first then n else M.succ n) x y) :
    f ◃ x ◃ n = f ◃ y ◃ n := by
  rw [getMap hf hx,getMap hf hy,getMap ((hb _).mp (hf.2 _ hx).1) hn,
    getMap ((hb _).mp (hf.2 _ hy).1) hn]
  apply hs n hn x y hx hy
  intro i hi
  have iω : M.mem i M.omega := by
    split at hi
    · exact omegaTrans M _ hn _ hi
    exact omegaTrans M _ (z.infinity.1.2 _ hn) _ hi
  rw [← getMap ((hb _).mp hx) iω,← getMap ((hb _).mp hy) iω]
  exact h i hi

theorem fixedBy {P : M.obj → M.obj → Prop} (hb : Space M B) (dp : DefRel M P)
    (ht : ∀ x, M.mem x B → ∃ y, M.mem y B ∧ P x y)
    (hs : ∀ n, M.mem n M.omega → ∀ a b v w, M.mem a B → M.mem b B →
      P a v → P b w → Agree M n a b → v ◃ n = w ◃ n) :
    ∃ x, M.mem x B ∧ P x x := by
  obtain ⟨g,hg,h⟩ := makeGraph dp ht (fun a ha v w hv hw h k =>
    streamEq ((hb _).mp hv) ((hb _).mp hw)
      (fun n hn => hs n hn a a v w ha ha h k (fun _ _ => rfl)))
  have h' (x) (hx : M.mem x B) : P x (g ◃ x) := by rw [getMap hg hx]; exact h x hx
  obtain ⟨x,hx,e⟩ := fixedPoint hb hg (fun n hn a b ha hb' eq =>
    hs n hn a b _ _ ha hb' (h' a ha) (h' b hb') eq)
  have px := h' x hx
  rw [e] at px
  exact ⟨x,hx,px⟩

theorem pairFirst (hb : Space M B) (hf : M.Map f B B) (hs : Causal M B f true) :
    ∃ y u, M.mem y B ∧ M.mem u B ∧ y ◃ M.empty = M.succ (f ◃ y ◃ M.empty) ∧
      f ◃ u ◃ M.empty = f ◃ y ◃ M.empty ∧
      (∀ i, M.mem i M.omega → u ◃ i = f ◃ y ◃ (M.succ i)) ∧
      ∀ i, M.mem i M.omega → y ◃ (M.succ i) = f ◃ u ◃ (M.succ i) := by
  let P := fun y v => v ◃ M.empty = M.succ (f ◃ y ◃ M.empty) ∧
    ∃ u, M.mem u B ∧ (∀ i, M.mem i M.omega → u ◃ i = f ◃ y ◃ (M.succ i)) ∧
      ∀ i, M.mem i M.omega → v ◃ (M.succ i) = f ◃ u ◃ (M.succ i)
  have dp : DefRel M P := by
    refine ⟨conj (T.eq (.app 0 2) (.succ (.app (.app 3 1) 2))) (ex (conj (.mem 0 5)
      (conj (.all (.imp (.mem 0 7) (T.eq (.app 1 0) (.app (.app 5 3) (.succ 0)))))
        (.all (.imp (.mem 0 7) (T.eq (.app 2 (.succ 0)) (.app (.app 5 1) (.succ 0)))))))),
      push M.empty (push f (push B (env M.omega))),fun y v => ?_⟩
    simp [P,eval,push,env]
  have ht (y) (hy : M.mem y B) : ∃ v, M.mem v B ∧ P y v := by
    obtain ⟨u,hu,e⟩ := tailB hb (getVal hf hy)
    obtain ⟨w,hw,k⟩ := tailB hb (getVal hf hu)
    obtain ⟨v,hv,h0,h⟩ := consB hb (z.infinity.1.2 _ (natVal hb (getVal hf hy)
      z.infinity.1.1)) hw
    exact ⟨v,hv,h0,u,hu,e,fun i hi => (h i hi).trans (k i hi)⟩
  have hstrict (n) (hn : M.mem n M.omega) (a b v w) (ha : M.mem a B)
      (hb' : M.mem b B) (h : P a v) (k : P b w) (eq : Agree M n a b) : v ◃ n = w ◃ n := by
    obtain ⟨h0,s,hss,es,vs⟩ := h
    obtain ⟨k0,t,htt,et,wt⟩ := k
    rcases pred hn with rfl | ⟨i,hi,rfl⟩
    · rw [h0,k0,causalAt hb hf hs hn ha hb' eq]
    rw [vs i hi,wt i hi]
    apply causalAt hb hf hs hn hss htt
    intro j hj
    have hj' := omegaTrans M _ hn j hj
    rw [es j hj',et j hj']
    apply causalAt hb hf hs (z.infinity.1.2 j hj') ha hb'
    apply agreeSub eq
    intro l hl
    exact (succMem.mp hl).elim (fun r => (natOrdinal hn).1 j hj l r) (fun r => r.symm ▸ hj)
  obtain ⟨y,hy,h0,u,hu,e,h⟩ := fixedBy hb dp ht hstrict
  exact ⟨y,u,hy,hu,h0,causalAt hb hf hs z.infinity.1.1 hu hy
    (fun _ hi => (z.empty_spec _ hi).elim),e,h⟩

theorem pairSecond (hb : Space M B) (hf : M.Map f B B) (hs : Causal M B f false) :
    ∃ x, M.mem x B ∧ x ◃ M.empty = M.empty ∧
      ∀ i, M.mem i M.omega → x ◃ (M.succ i) = f ◃ (f ◃ x) ◃ i := by
  let P := fun a b => b ◃ M.empty = M.empty ∧
    ∀ i, M.mem i M.omega → b ◃ (M.succ i) = f ◃ (f ◃ a) ◃ i
  have dp : DefRel M P := by
    refine ⟨conj (T.eq (.app 0 2) 2) (.all (.imp (.mem 0 5)
      (T.eq (.app 1 (.succ 0)) (.app (.app 4 (.app 4 2)) 0)))),
      push M.empty (push f (env M.omega)),fun a b => ?_⟩
    simp [P,eval,push,env]
  refine fixedBy hb dp (fun a ha => consB hb z.infinity.1.1 (getVal hf (getVal hf ha))) ?_
  rintro n hn a b v w ha hb' ⟨h0,h⟩ ⟨k0,k⟩ eq
  rcases pred hn with rfl | ⟨i,hi,rfl⟩
  · exact h0.trans k0.symm
  rw [h i hi,k i hi]
  apply causalAt hb hf hs hi (getVal hf ha) (getVal hf hb')
  intro j hj
  apply causalAt hb hf hs (omegaTrans M _ hn _ hj) ha hb'
  apply agreeSub eq
  intro l hl
  exact (succMem.mp hl).elim (fun r => (natOrdinal hn).1 j hj l r) (fun r => r.symm ▸ hj)

end IU611
