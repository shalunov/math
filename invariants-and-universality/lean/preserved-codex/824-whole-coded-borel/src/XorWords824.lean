import Degree824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {z x y s t u n l : M.obj}

/-- Translation on a binary word of length n, also used with n = omega. -/
def xorAt (M : Sets.{u}) (z n x y : M.obj) :=
  ∀ i, M.mem i n → (M.app y i = M.one ↔ ¬ (M.app x i = M.one ↔ M.app z i = M.one))

def xorF (z n x y o : Nat) :=
  Formula.all (.imp (.mem 0 (n+1)) (equiv (cell (y+1) 0 (o+1))
    (neg (equiv (cell (x+1) 0 (o+1)) (cell (z+1) 0 (o+1))))))

theorem xor_symm (e : xorAt M z n x y) : xorAt M z n y x := by
  intro i t
  have a := e i t
  by_cases b : M.app z i = M.one <;> simp [b] at a ⊢
  · exact ⟨fun u w => (a.mp w) u,fun t => Classical.byContradiction fun v => t (a.mpr v)⟩
  · exact a.symm

theorem xor_prefix (d : M.sub l n) (e : xorAt M z n x y)
    (p : Word.begins M x l s) (q : Word.begins M y l t) : xorAt M z l s t := by
  intro i a
  rw [← p i a,← q i a]
  exact e i (d i a)

include h
theorem xor_single (b : M.Map y n M.two) (c : M.Map t n M.two)
    (e : xorAt M z n x y) (f : xorAt M z n x t) : y = t := by
  apply h.graph_ext b c
  intro i j
  exact h.bit_present (b.2 i j).1 (c.2 i j).1 ((e i j).trans (f i j).symm)

theorem xor_real (rz : real M z) (rx : real M x) :
    ∃ y, real M y ∧ xorAt M z M.omega x y := by
  obtain ⟨y,ry,b⟩ := h.characteristic (neg (equiv (cell 1 0 3) (cell 2 0 3)))
    (push x (push z fun _ => M.one))
  refine ⟨y,ry,?_⟩
  intro i j
  rw [b i j,neg_ok,equiv_ok,cell_ok _ h,cell_ok _ h]
  exact not_congr (iff_congr (h.cell_app rx j M.one) (h.cell_app rz j M.one))

theorem xor_word (rz : real M z) (nn : nat M n) (m : M.Map s n M.two) :
    ∃ t, M.Map t n M.two ∧ xorAt M z n s t := by
  obtain ⟨x,r,p⟩ := Game.continuation h (n := ⟨n,nn⟩) m
  obtain ⟨y,v,b⟩ := xor_real h rz r
  obtain ⟨t,w,q⟩ := Game.initial h v ⟨n,nn⟩
  exact ⟨t,w,xor_prefix (fun _ u => h.lt_nat nn u) b p q⟩

theorem xor_ok (v : Nat → M.obj) (a b c d e : Nat) (o : v e = M.one)
    (rz : real M (v a)) (nn : nat M (v b)) (s' : M.Map (v c) (v b) M.two)
    (t' : M.Map (v d) (v b) M.two) :
    (xorF a b c d e).holds M.mem v ↔ xorAt M (v a) (v b) (v c) (v d) := by
  simp only [xorF,all_ok,imp_ok,mem_ok,equiv_ok,neg_ok,cell_ok _ h,push,o]
  refine forall_congr' fun i => imp_congr_right fun j => ?_
  rw [h.cell_app t' j,h.cell_app s' j,h.cell_app rz (h.lt_nat nn j)]

/-- Given a family U of cylinders, V consists exactly of their translates. -/
def xorFamily (M : Sets.{u}) (z U V : M.obj) :=
  ∀ s l, nat M l → M.Map s l M.two →
    (M.mem s V ↔ ∃ t, M.mem t U ∧ M.Map t l M.two ∧ xorAt M z l s t)

theorem xor_family (rz : real M z) (U : M.obj) : ∃ V, xorFamily M z U V := by
  let f := someQ (someQ (both (.mem 1 3) (both (mapGraph 2 1 4)
    (both (.mem 0 5) (both (mapGraph 0 1 4) (xorF 6 1 2 0 7))))))
  let v := push M.omega (push M.two (push U (push z fun _ => M.one)))
  obtain ⟨H,y⟩ := Game.finite_domain h
  obtain ⟨V,a⟩ := h.separation f v H
  refine ⟨V,?_⟩
  intro s l nl w
  rw [a,and_iff_right ((y s).mpr ⟨⟨l,nl⟩,w⟩)]
  simp only [f,some_ok,both_ok,mem_ok,mapGraph_ok h,push,v]
  have j (t) (m : M.Map t l M.two) :=
    xor_ok h (push t (push l (push s v))) 6 1 2 0 7 rfl rz nl w m
  constructor
  · rintro ⟨i,t,ni,d,e,m,p⟩
    have r : i = l := congrArg Subtype.val (Game.length_unique h (n := ⟨i,ni⟩) (m := ⟨l,nl⟩) d w)
    subst i
    exact ⟨t,e,m,(j t m).mp p⟩
  · rintro ⟨t,e,m,p⟩
    exact ⟨l,t,nl,w,e,m,(j t m).mpr p⟩
end Brief824.Degree
