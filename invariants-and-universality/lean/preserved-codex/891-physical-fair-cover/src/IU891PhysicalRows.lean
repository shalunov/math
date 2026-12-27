import IU891ReverseZF
import IU884InternalColumns
import IU881Law

/-! Native tape addresses of the literal row product. -/

open IU823FO
open InvariantsUniversality.Internal884
open InvariantsUniversality.Internal884.ZF
open InvariantsUniversality.Internal884.Column
noncomputable section

namespace IU891.Cover

universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500

variable {M : Model.{u}} {I a b x y f U V W A D : M.obj}

theorem edge_mem : edge f x y ↔ M.mem (M.ordered x y) f := edge_iff

theorem pair_mem : M.mem (M.ordered x y) (prod a b) ↔ M.mem x a ∧ M.mem y b :=
  op_mem (x:=x) (y:=y) (a:=a) (b:=b)

theorem idx_sub (hI : I = M.omega ∨ M.mem I M.omega) : M.sub I M.omega := by
  rcases hI with rfl|h
  · exact fun _ p => p
  · exact nat_sub I h

theorem norm_v (hx : M.mem x M.omega) : (asN M x).v = x :=
  congrArg N.v (asN_v (⟨x,hx⟩ : N M))

/-- The actual graph on pairs uses the same Cantor pairing as IU881.row. -/
def addr (M : Model.{u}) (I : M.obj) :=
  IU881.cut M (prod (prod I M.omega) M.omega) fun z =>
    ∃ i j, M.mem i I ∧ M.mem j M.omega ∧
      z = M.ordered (M.ordered i j) (cp (asN M i) (asN M j)).v

theorem addr_mem (z : M.obj) :
    M.mem z (addr M I) ↔ ∃ i j, M.mem i I ∧ M.mem j M.omega ∧
      z = M.ordered (M.ordered i j) (cp (asN M i) (asN M j)).v := by
  unfold addr
  refine (IU881.mem_cut _ (by fd) z).trans ⟨And.right,fun e => ⟨?_,e⟩⟩
  obtain ⟨i,j,hi,hj,rfl⟩ := e
  exact pair_mem.mpr ⟨pair_mem.mpr ⟨hi,hj⟩,(cp (asN M i) (asN M j)).ok⟩

theorem addr_edge :
    edge (addr M I) x y ↔ ∃ i j, M.mem i I ∧ M.mem j M.omega ∧
      x = M.ordered i j ∧ y = (cp (asN M i) (asN M j)).v := by
  rw [edge_mem,addr_mem]
  constructor
  · rintro ⟨i,j,hi,hj,e⟩
    exact ⟨i,j,hi,hj,IU823FO.op_inj (M:=M) e⟩
  · rintro ⟨i,j,hi,hj,rfl,rfl⟩
    exact ⟨i,j,hi,hj,rfl⟩

theorem addr_injection (hI : I = M.omega ∨ M.mem I M.omega) :
    Injection (addr M I) (prod I M.omega) M.omega := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,j,hi,hj,d⟩ := (addr_mem z).mp hz
    exact ⟨_,_,pair_mem.mpr ⟨hi,hj⟩,(cp (asN M i) (asN M j)).ok,op_spec.mpr d⟩
  · intro z hz
    obtain ⟨i,j,hi,hj,rfl⟩ := prod_elim hz
    exact ⟨_,addr_edge.mpr ⟨i,j,hi,hj,rfl,rfl⟩⟩
  · intro z a b ha hb
    obtain ⟨i,j,_,_,rfl,rfl⟩ := addr_edge.mp ha
    obtain ⟨l,k,_,_,e,rfl⟩ := addr_edge.mp hb
    obtain ⟨rfl,rfl⟩ := IU823FO.op_inj (M:=M) e
    rfl
  · intro a b y ha hb
    obtain ⟨i,j,hi,hj,rfl,rfl⟩ := addr_edge.mp ha
    obtain ⟨l,k,hl,hk,rfl,e⟩ := addr_edge.mp hb
    obtain ⟨u,v⟩ := cp_inj (N.ext e)
    have il := congrArg N.v u
    have jk := congrArg N.v v
    rw [norm_v (idx_sub hI _ hi),norm_v (idx_sub hI _ hl)] at il
    rw [norm_v hj,norm_v hk] at jk
    rw [il,jk]

/-- A separated subset of the physical coordinates on the original tape. -/
def physicalRows (I : M.obj) (z : IU823FO.Real M) :=
  IU881.cut M (prod I M.omega) fun t =>
    ∃ u, M.mem (M.ordered t u) (addr M I) ∧ M.mem u z.v

theorem physical_mem (z : IU823FO.Real M) (t : M.obj) :
    M.mem t (physicalRows I z) ↔ M.mem t (prod I M.omega) ∧
      ∃ u, M.mem (M.ordered t u) (addr M I) ∧ M.mem u z.v :=
  IU881.mem_cut _ (by fd) t

theorem physical_sub (I : M.obj) (z : IU823FO.Real M) :
    Sub (physicalRows I z) (prod I M.omega) :=
  fun t ht => ((physical_mem z t).mp ht).1

theorem physical_pull (hI : I = M.omega ∨ M.mem I M.omega) (z : IU823FO.Real M) :
    Pull (addr M I) z.v (physicalRows I z) := by
  intro t
  refine (physical_mem z t).trans ?_
  constructor
  · rintro ⟨_,u,hu,h⟩
    exact ⟨u,edge_mem.mpr hu,h⟩
  · rintro ⟨u,hu,h⟩
    exact ⟨((addr_injection hI).1.val hu).1,u,edge_mem.mp hu,h⟩

theorem physical_bit (hI : I = M.omega ∨ M.mem I M.omega)
    (z : IU823FO.Real M) {i j : M.obj} (hi : M.mem i I) (hj : M.mem j M.omega) :
    M.mem (M.ordered i j) (physicalRows I z) ↔ M.mem (cp (asN M i) (asN M j)).v z.v :=
  (addr_injection hI).read_pull (physical_pull hI z)
    (addr_edge.mpr ⟨_,_,hi,hj,rfl,rfl⟩)

theorem physical_row (hI : I = M.omega ∨ M.mem I M.omega)
    (z : IU823FO.Real M) {i : M.obj} (hi : M.mem i I) :
    Row (physicalRows I z) i (IU881.row M z (asN M i)).v := by
  refine ⟨(IU881.row M z (asN M i)).sub,?_⟩
  intro j hj
  change M.mem j M.omega at hj
  have r := IU881.row_spec z (asN M i) (asN M j)
  rw [norm_v hj] at r
  exact r.trans ((physical_bit hI z hi hj).symm.trans edge_mem.symm)

theorem physical_row_iff (hI : I = M.omega ∨ M.mem I M.omega)
    (z : IU823FO.Real M) {i : M.obj} (hi : M.mem i I) (r : M.obj) :
    Row (physicalRows I z) i r ↔ r = (IU881.row M z (asN M i)).v := by
  have d := physical_row hI z hi
  constructor
  · intro h
    apply M.ext
    intro j
    by_cases hj : M.mem j M.omega
    · exact (h.2 j hj).trans (d.2 j hj).symm
    · exact iff_of_false (fun v => hj (h.1 j v)) (fun v => hj (d.1 j v))
  · rintro rfl
    exact d

theorem physical_empty (z : IU823FO.Real M) : physicalRows M.empty z = M.empty := by
  apply M.ext
  intro t
  refine iff_of_false ?_ (M.empty_spec _)
  intro ht
  obtain ⟨i,_,hi,_⟩ := prod_elim (physical_sub _ z t ht)
  exact M.empty_spec i hi

end IU891.Cover
