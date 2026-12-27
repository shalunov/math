import IdealRestriction824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
open IU16410
namespace Brief824.Table
open Indexed Syntax Approx
universe u
variable {M : Sets.{u}} (h : ZF M) {W l f g v : M.obj}

def names (M : Sets.{u}) (W l v f : M.obj) :=
  M.Map f l M.omega ∧ ∀ i, M.mem i l → ∀ j k, idx M i j k →
    (M.atPair W v k ↔ M.atPair f i j)
include h
theorem unique (nl : nat M l) (a : names M W l v f) (b : names M W l v g) : f = g := by
  refine h.graph_ext a.1 b.1 ?_
  intro i il
  obtain ⟨k,u⟩ := Address.index_total h (h.lt_nat nl il) (a.1.2 _ il).1
  have e := (b.2 _ il _ k u).mp ((a.2 _ il _ k u).mpr (a.1.2 _ il).2)
  exact (h.fmap b.1 e).2.symm

theorem assign (w : works M W) (nl : nat M l) (m : M.Map f l M.omega) :
    ∃ v, nat M v ∧ names M W l v f := by
  have a : RelIn M (fun i k => ∃ j, idx M i.val j k.val ∧ M.atPair f i.val j) := by
    refine rel_by h _ (someQ (both (Syntax.index 4 2 0 1) (cell 5 2 0)))
      (push M.omega fun _ => f) ?_
    intro i k t
    rw [some_ok]
    apply exists_congr
    intro j
    rw [both_ok,index_ok h _ _ _ _ _ rfl,cell_ok _ h]
    rfl
  obtain ⟨E,e⟩ := a
  obtain ⟨n,nn,b⟩ := uniform h E M.omega _ nl
  obtain ⟨S,s⟩ := h.separation (someQ (both (.mem 0 2) (cell 3 0 1)))
    (push l fun _ => E) M.omega
  have u : ∀ k, M.mem k S ↔ nat M k ∧ ∃ i, M.mem i l ∧ M.atPair E i k := by
    intro k
    rw [s]
    simp only [some_ok,both_ok,mem_ok,cell_ok _ h,push,nat]
  obtain ⟨r,nr,d⟩ := select h w S _ nn
  refine ⟨r,nr,m,?_⟩
  intro i il j k t
  have ni := t.1
  have nk := t.2.2.1
  rw [d k nk,u]
  constructor
  · rintro ⟨_,_,a,al,z⟩
    obtain ⟨j',t',aj⟩ := (e ⟨a,h.lt_nat nl al⟩ ⟨k,nk⟩).mp z
    obtain ⟨rfl,rfl⟩ := Address.unique h t t'
    exact aj
  · intro ij
    have z := (e ⟨i,ni⟩ ⟨k,nk⟩).mpr ⟨j,t,ij⟩
    obtain ⟨k',kn,z',nk'⟩ := b _ il ⟨k,nk,z,nk⟩
    obtain ⟨j',t',ij'⟩ := (e ⟨i,ni⟩ ⟨k',nk'⟩).mp z'
    have eq : j' = j := (h.fmap m ij').2.symm.trans (h.fmap m ij).2
    subst j'
    exact ⟨(Address.index_unique h t' t) ▸ kn,nk,i,il,z⟩

def form (w W l v f : Nat) : Formula :=
  both (mapGraph f l w) (.all (.imp (.mem 0 (l+1)) (.all (.all
    (.imp (Syntax.index (w+3) 2 1 0) (equiv (cell (W+3) (v+3) 0) (cell (f+3) 2 1)))))))

theorem form_ok (s : Nat → M.obj) (w W l v f : Nat) (hw : s w = M.omega) :
    (form w W l v f).holds M.mem s ↔ names M (s W) (s l) (s v) (s f) := by
  simp only [form,both_ok,mapGraph_ok h _,all_ok,imp_ok,mem_ok,cell_ok _ h,equiv_ok,push,hw,names]
  refine and_congr Iff.rfl (forall_congr' fun i => imp_congr Iff.rfl
    (forall_congr' fun j => forall_congr' fun k => imp_congr ?_ Iff.rfl))
  exact index_ok h (push k (push j (push i s))) (w+3) 2 1 0 hw
end Brief824.Table
