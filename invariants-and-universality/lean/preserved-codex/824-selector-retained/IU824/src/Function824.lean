import Readout824
import Oracle824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410
namespace Brief824
universe u v
variable {N : Sets.{u}} {M : Sets.{v}}
namespace ReadSyntax
open Syntax
def equation (w z o d p x V a k i : Nat) : Formula :=
  .imp (index w a k i) (equiv (.mem i V) (either
    (both (.eq a z) (cell x k o)) (either (both (.eq a o) (cell x k o))
      (both (neg (.mem a d)) (.all (.imp (arc (w+1) (o+1) (p+1) (i+1) 0)
        (neg (.mem 0 (V+1)))))))))
def correct (w z o d p x V : Nat) := both
  (.all (.imp (.mem 0 (V+1)) (.mem 0 (w+1))))
  (.all (.all (.all (equation (w+3) (z+3) (o+3) (d+3) (p+3) (x+3) (V+3) 2 1 0))))
def agrees (w o d y V : Nat) : Formula :=
  .all (.imp (.mem 0 (w+1)) (equiv (cell (y+1) 0 (o+1))
    (someQ (both (index (w+2) (d+2) 1 0) (.mem 0 (V+2))))))
def graph (w z o d p x y : Nat) :=
  both (mapGraph y w d)
    (someQ (both (correct (w+1) (z+1) (o+1) (d+1) (p+1) (x+1) 0)
      (agrees (w+1) (o+1) (d+1) (y+1) 0)))

variable (h : ZF M) (s : Nat → M.obj)
include h
theorem one_cell {k x : M.obj} (hx : real M x) (nk : nat M k) :
    M.atPair x k M.one ↔ M.app x k = M.one :=
  ⟨fun e => (h.fmap hx e).2,fun e => e ▸ (hx.2 _ nk).2⟩

theorem eq_ok' (w z o d p x V a k i : Nat) (hw : s w = M.omega) (hz : s z = M.empty)
    (ho : s o = M.one) (hd : s d = M.two) (hp : real M (s p)) (hx : real M (s x)) :
    (equation w z o d p x V a k i).holds M.mem s ↔
    (idx M (s a) (s k) (s i) → (M.mem (s i) (s V) ↔
      (s a = M.empty ∧ M.app (s x) (s k) = M.one) ∨
      (s a = M.one ∧ M.app (s x) (s k) = M.one) ∨
      (¬ M.mem (s a) M.two ∧ ∀ l, edge M (s p) (s i) l → ¬ M.mem l (s V)))) := by
  rw [equation,imp_ok,index_ok h _ _ _ _ _ hw]
  apply imp_congr_right
  intro ind
  simp only [equiv_ok,either_ok,both_ok,eq_ok,cell_ok _ h,mem_ok,neg_ok,all_ok,imp_ok,
    hz,ho,hd,one_cell h hx ind.2.1]
  apply iff_congr Iff.rfl
  apply or_congr_right
  apply or_congr_right
  apply and_congr_right
  intro _
  apply forall_congr'
  intro l
  rw [arc_ok h (push l s) (w+1) (o+1) (p+1) _ _ hw ho hp]
  rfl

theorem correct_ok (w z o d p x V : Nat) (hw : s w = M.omega) (hz : s z = M.empty)
    (ho : s o = M.one) (hd : s d = M.two) (hp : real M (s p)) (hx : real M (s x)) :
    (correct w z o d p x V).holds M.mem s ↔ Circuit.correct M (s p) (s x) (s x) (s V) := by
  simp only [correct,both_ok,all_ok,imp_ok,mem_ok,push,hw]
  apply and_congr_right
  intro _
  exact forall_congr' fun a => forall_congr' fun k => forall_congr' fun i =>
    eq_ok' h (push i (push k (push a s))) (w+3) (z+3) (o+3) (d+3)
      (p+3) (x+3) (V+3) 2 1 0 hw hz ho hd hp hx

theorem agrees_ok (w o d y V : Nat) (hw : s w = M.omega) (ho : s o = M.one) (hd : s d = M.two)
    (hy : real M (s y)) : (agrees w o d y V).holds M.mem s ↔
      ∀ k, nat M k → (M.app (s y) k = M.one ↔ ∃ t, idx M M.two k t ∧ M.mem t (s V)) := by
  rw [agrees,all_ok]
  apply forall_congr'
  intro k
  rw [imp_ok,mem_ok]
  simp only [push,hw]
  apply imp_congr_right
  intro nk
  rw [equiv_ok,cell_ok _ h,some_ok]
  simp only [push,ho,one_cell h hy nk]
  apply iff_congr Iff.rfl
  apply exists_congr
  intro t
  rw [both_ok,index_ok h (push t (push k s)) (w+2) _ _ _ hw,mem_ok]
  simp only [push,hd]

theorem graph_ok (w z o d p x y : Nat) (hw : s w = M.omega) (hz : s z = M.empty)
    (ho : s o = M.one) (hd : s d = M.two) (hp : code M (s p)) (hx : real M (s x)) :
    (graph w z o d p x y).holds M.mem s ↔ reads M (s p) (s x) (s y) := by
  rw [graph,both_ok,mapGraph_ok h,hw,hd,some_ok]
  apply and_congr_right
  intro hy
  obtain ⟨V,cv,tests⟩ := Circuit.all_tests h hp hx hx
  have norm : ∀ U, (both (correct (w+1) (z+1) (o+1) (d+1) (p+1) (x+1) 0)
      (agrees (w+1) (o+1) (d+1) (y+1) 0)).holds M.mem (push U s) ↔
      Circuit.correct M (s p) (s x) (s x) U ∧
      (∀ k, nat M k → (M.app (s y) k = M.one ↔ ∃ t, idx M M.two k t ∧ M.mem t U)) := by
    intro U
    rw [both_ok,correct_ok h (push U s) (w+1) (z+1) (o+1) (d+1) (p+1) (x+1) _ hw hz ho hd hp.1 hx,
      agrees_ok h (push U s) (w+1) (o+1) (d+1) (y+1) _ hw ho hd hy]
    rfl
  constructor
  · rintro ⟨U,hU⟩
    obtain ⟨cu,b⟩ := (norm U).mp hU
    obtain ⟨W,_,uniq⟩ := Circuit.semantics h hp hx hx
    have eq := (uniq U cu).trans (uniq V cv).symm
    subst U
    exact fun k nk => (b k nk).trans (tests k).symm
  · exact fun b => ⟨V,(norm V).mpr ⟨cv,fun k nk => (b k nk).trans (tests k)⟩⟩
end ReadSyntax

def represented (M : Sets.{u}) (p f : M.obj) :=
  (∃ C, (∀ x, M.mem x C ↔ real M x) ∧ M.Map f C C) ∧
    code M p ∧ ∀ x i, real M x → nat M i →
      (M.app (M.app f x) i = M.one ↔ eval M p x x i)

theorem codedMap_iff (f : M.obj) : codedMap M f ↔ ∃ p, represented M p f := by
  constructor
  · exact fun ⟨m,p,hp,r⟩ => ⟨p,m,hp,r⟩
  · exact fun ⟨p,m,hp,r⟩ => ⟨m,p,hp,r⟩

namespace ZF
open Syntax
variable (h : ZF M)
include h

/-- For each code, the function of all the output-bit tests is a single
internal set graph obtained by Replacement. -/
theorem read_function {p : M.obj} (hp : code M p) : ∃ f, represented M p f := by
  obtain ⟨C,hC⟩ := h.cantor_exists
  let q := someQ (both (ord 1 2 0) (ReadSyntax.graph 3 4 5 6 7 2 0))
  let s := push M.omega (push M.empty (push M.one (push M.two fun _ => p)))
  have spec : ∀ x, M.mem x C → ∀ t, q.holds M.mem (push t (push x s)) ↔
      ∃ y, t = M.ordered x y ∧ reads M p x y := by
    intro x hx t
    unfold q
    rw [some_ok]
    apply exists_congr
    intro y
    rw [both_ok,ord_ok _ h,ReadSyntax.graph_ok h _ _ _ _ _ _ _ _ rfl rfl rfl rfl hp ((hC x).mp hx)]
    rfl
  obtain ⟨f,hf⟩ := h.replacement q s C (by
    intro x hx
    obtain ⟨y,hy,uy⟩ := h.read_value hp ((hC x).mp hx)
    refine ⟨_,(spec _ hx _).mpr ⟨y,rfl,hy⟩,?_⟩
    intro t ht
    obtain ⟨z,rfl,hz⟩ := (spec _ hx _).mp ht
    rw [uy z hz])
  have graph : ∀ x y, M.atPair f x y ↔ M.mem x C ∧ reads M p x y := by
    intro x y
    constructor
    · intro xy
      obtain ⟨u,hu,t⟩ := (hf _).mp xy
      obtain ⟨v,e,r⟩ := (spec _ hu _).mp t
      obtain ⟨rfl,rfl⟩ := h.ordered_inj e
      exact ⟨hu,r⟩
    · exact fun ⟨hx,r⟩ => (hf _).mpr ⟨x,hx,(spec _ hx _).mpr ⟨y,rfl,r⟩⟩
  have m : M.Map f C C := by
    apply (h.map_via_cells ..).mpr
    constructor
    · intro t ht
      obtain ⟨x,hx,r⟩ := (hf _).mp ht
      obtain ⟨y,rfl,ry⟩ := (spec _ hx _).mp r
      exact ⟨_,_,hx,(hC _).mpr ry.1,rfl⟩
    · intro x hx
      obtain ⟨y,hy,uy⟩ := h.read_value hp ((hC _).mp hx)
      exact ⟨y,(graph ..).mpr ⟨hx,hy⟩,fun z hz => uy z ((graph ..).mp hz).2⟩
  refine ⟨f,⟨C,hC,m⟩,hp,?_⟩
  intro x i hx hi
  exact ((graph ..).mp (m.2 x ((hC x).mpr hx)).2).2.2 i hi

omit h in
theorem real_image {p f x : M.obj} (e : represented M p f) (hx : real M x) :
    real M (M.app f x) := by
  obtain ⟨C,hC,m⟩ := e.1
  exact (hC _).mp (m.2 _ ((hC _).mpr hx)).1

theorem unique_read {p f g : M.obj} (e : represented M p f) (d : represented M p g) :
    f = g := by
  obtain ⟨C,hC,m⟩ := e.1
  obtain ⟨D,hD,n⟩ := d.1
  have eq := h.ext C D fun x => (hC x).trans (hD x).symm
  subst D
  apply h.graph_ext m n
  intro x hx
  have rx := (hC _).mp hx
  exact h.bit_ext (real_image e rx) (real_image d rx)
    fun k hk => (e.2.2 x k rx hk).trans (d.2.2 x k rx hk).symm
end ZF

namespace Inner
variable (j : Inner N M)
/-- An outer function with an old code restricts to an internal function
with the very same code. No completeness assumption on the old reals. -/
theorem restrict_read {p : N.obj} {f : M.obj} (e : represented M (j.i p) f) :
    ∃ g, represented N p g ∧ ∀ x, real N x → M.app f (j.i x) = j.i (N.app g x) := by
  have hp := (j.code_iff p).mp e.2.1
  obtain ⟨g,d⟩ := j.inside.read_function hp
  refine ⟨g,d,?_⟩
  intro x hx
  have rx := (j.real_iff x).mpr hx
  have gx := ZF.real_image d hx
  apply j.outside.bit_ext (ZF.real_image e rx) ((j.real_iff _).mpr gx)
  intro k nk
  obtain ⟨i,hi,rfl⟩ := j.nat_back nk
  rw [e.2.2 _ _ rx nk,j.eval_iff hp hx hx,j.app gx hi,← j.one,j.eq_iff,d.2.2 _ _ hx hi]

theorem restrict_principal {p : N.obj} {f : M.obj} (e : represented M (j.i p) f) :
    ∃ g, represented N p g ∧ ∀ x r, real N x → real N r →
      (tle M (j.i r) (M.app f (j.i x)) ↔ tle N r (N.app g x)) := by
  obtain ⟨g,d,agree⟩ := j.restrict_read e
  refine ⟨g,d,?_⟩
  intro x r hx hr
  rw [agree x hx,j.tle_iff hr (ZF.real_image d hx)]
end Inner
end Brief824
