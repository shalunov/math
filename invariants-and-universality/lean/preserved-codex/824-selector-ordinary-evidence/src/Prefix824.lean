import Cylinder824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.Word
open Indexed Syntax UnionCode
universe u
variable {M : Sets.{u}} (h : ZF M)

def begins (M : Sets.{u}) (x n f : M.obj) :=
  ∀ j, M.mem j n → M.app x j = M.app f j

theorem basic {n v : O M} {f : M.obj} (hf : M.Map f n.val M.two)
    (s : ∀ j, M.mem j n.val → (M.app f j = M.one ↔ marked M v.val j))
    {x : M.obj} (rx : real M x) :
    cylinder h x (pair h n v) ↔ begins M x n.val f := by
  rw [cylinder_spec]
  constructor
  · exact fun a j u => h.bit_present (rx.2 _ (h.lt_nat n.property u)).1
      (hf.2 _ u).1 ((a _ u).trans (s _ u).symm)
  · intro a j u
    rw [a j u]
    exact s _ u

theorem every_prefix {n f : M.obj} (nn : nat M n) (hf : M.Map f n M.two) :
    ∃ i : O M, ∀ x, real M x → (cylinder h x i ↔ begins M x n f) := by
  obtain ⟨S,s⟩ := h.separation (cell 1 0 2) (push f fun _ => M.one) n
  obtain ⟨v,nv,b⟩ := cover h S n nn
  let a : O M := ⟨n,nn⟩
  let d : O M := ⟨v,nv⟩
  refine ⟨pair h a d,fun _ rx => basic h (n := a) (v := d) hf ?_ rx⟩
  intro j jn
  change M.mem j n at jn
  change _ ↔ marked M v j
  rw [b _ (h.lt_nat nn jn),s,cell_ok _ h]
  simp only [push,jn,true_and,h.cell_app hf jn]

theorem only_prefix (i : O M) :
    ∃ n f, nat M n ∧ M.Map f n M.two ∧
      ∀ x, real M x → (cylinder h x i ↔ begins M x n f) := by
  obtain ⟨n,v,rfl⟩ := decompose h i
  obtain ⟨E,e⟩ := mark_table h
  obtain ⟨r,rr,a⟩ := h.characteristic (cell 1 2 0) (push E fun _ => v.val)
  have bit : ∀ j, nat M j → (M.app r j = M.one ↔ marked M v.val j) := by
    intro j nj
    rw [a _ nj,cell_ok _ h]
    exact e _ _ v.property nj
  obtain ⟨f,mf,eq⟩ := h.tabulate (D := n.val) (Y := M.two)
    (fun j y => M.app r j = y) (cell 3 2 0) (fun _ => r)
    (fun j jn y t => by rw [cell_ok _ h]; exact h.cell_app rr (h.lt_nat n.property jn) y)
    (fun j jn => ⟨_,(rr.2 _ (h.lt_nat n.property jn)).1,rfl,fun _ a => a.symm⟩)
  refine ⟨n.val,f,n.property,mf,fun _ rx => basic h (n := n) (v := v) mf ?_ rx⟩
  intro j jn
  rw [← eq _ jn,bit _ (h.lt_nat n.property jn)]

/- An internal countable disjunction, simultaneously for all outputs. -/
include h in
theorem anyOf {p : M.obj} (hp : code M p) {R : Wire M} (r : RelIn M R) :
    ∃ q, code M q ∧ ∀ x y, real M x → real M y → ∀ i : O M,
      (eval M q x y i.val ↔ ∃ j : O M, R i j ∧ eval M p x y j.val) := by
  have nil : RelIn M (fun _ _ => False) :=
    ⟨M.empty,fun x y => ⟨fun a => h.empty_spec _ a,False.elim⟩⟩
  obtain ⟨u,cu,a⟩ := conjunction h hp nil r
  obtain ⟨q,cq,b⟩ := conjunction h cu nil (diag h)
  refine ⟨q,cq,?_⟩
  intro x y rx ry i
  rw [b _ _ rx ry]
  constructor
  · intro c
    apply Classical.byContradiction
    intro none
    exact c.2 i rfl ((a _ _ rx ry i).mpr ⟨fun _ => False.elim,
      fun j ij e => none ⟨j,ij,e⟩⟩)
  · rintro ⟨j,ij,yj⟩
    refine ⟨fun _ => False.elim,?_⟩
    rintro k rfl z
    exact ((a _ _ rx ry _).mp z).2 j ij yj
end Brief824.Word
