import SwapTest824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.Run
open Indexed Syntax UnionCode Approx
universe u
variable {M : Sets.{u}} (h : ZF M) {q t : Program M} {W b c x n : M.obj}

def simultaneous (q t : Program M) (b c W : M.obj) : Wire M :=
  fun i j => openAt q b W i j ∧ openAt t c W i j
include h
theorem joint_in (pq : program q) (pt : program t) (rb : real M b) (rc : real M c) (W : M.obj) :
    RelIn M (simultaneous q t b c W) := by
  obtain ⟨E,e⟩ := open_table h pq rb W
  obtain ⟨F,f⟩ := open_table h pt rc W
  refine rel_by h _ (both (cell 3 1 0) (cell 4 1 0)) (push E fun _ => F) ?_
  intro i j z
  rw [both_ok,cell_ok _ h,cell_ok _ h]
  exact and_congr (e i j) (f i j)

theorem eventual_bound (p : program q) (a : run q b x n) :
    ∃ k, nat M k ∧ ∀ m, nat M m → M.mem k m → stopped q b x n m := by
  obtain ⟨r,pc,R,B,nr,mp,mr,d⟩ := a
  obtain ⟨k,nk,g⟩ := bounded h p nr mp mr d
  exact ⟨k,nk,fun m nm km => ⟨r,pc,R,B,nr,mp,mr,d,fun i ir =>
    Address.lt_trans h nm (g i ir) km⟩⟩

theorem joint_cover {V : M.obj} (p : program q) (z : program t) (rx : real M x)
    (w : works M W) (a : ∀ i, Holds M V (pair h (zero h) i) ↔ onBit M x i) :
    Layer.cover (simultaneous q t b c W) (wire h W true) (wire h W false) (Holds M V) ↔
    (∀ n, nat M n → run q b x n) ∧ (∀ n, nat M n → run t c x n) := by
  constructor
  · intro d
    constructor
    · apply (covers h p rx w a).mp
      intro i
      obtain ⟨j,e,f⟩ := d i
      exact ⟨j,e.1,f⟩
    · apply (covers h z rx w a).mp
      intro i
      obtain ⟨j,e,f⟩ := d i
      exact ⟨j,e.2,f⟩
  · rintro ⟨d,u⟩ i
    obtain ⟨k,nk,f⟩ := eventual_bound h p (d i.val i.property)
    obtain ⟨l,nl,g⟩ := eventual_bound h z (u i.val i.property)
    obtain ⟨m,nm,km,lm⟩ := enlarge h nk nl
    obtain ⟨A,e⟩ := h.separation (cell 1 0 2) (push x fun _ => M.one) m
    obtain ⟨v,nv,s⟩ := select h w A _ nm
    have pat : pattern M W m v x := by
      intro j jm
      have nj := h.lt_nat nm jm
      rw [s j nj,e,cell_ok _ h]
      simp only [push,jm,true_and,h.cell_app rx nj]
    obtain ⟨j,r⟩ := Address.index_total h nm nv
    let key : O M := ⟨j,r.2.2.1⟩
    exact ⟨key,⟨⟨m,v,r,x,rx,pat,f m nm km⟩,⟨m,v,r,x,rx,pat,g m nm lm⟩⟩,
      (applies h a key).mpr ⟨m,v,r,pat⟩⟩

def joint (q t : Program M) (b c p r : M.obj) :=
  ∃ x, real M x ∧ I M p x r ∧ (∀ n, nat M n → run q b x n) ∧ (∀ n, nat M n → run t c x n)
theorem joint_solution {p r : M.obj} {D : System M}
    (pq : program q) (pt : program t) (w : works M W) (u : Bad.realizes h D p r false true)
    (cp : code M p) (rr : real M r) :
    (∃ V, sat D V ∧ Layer.cover (simultaneous q t b c W)
      (wire h W true) (wire h W false) (Holds M V)) ↔ joint q t b c p r := by
  constructor
  · rintro ⟨V,s,z⟩
    obtain ⟨x,rx,a⟩ := Bad.first h V
    have g := Bad.read h u s a
    have e := (emitted h cp rx rr g (zero h)).mpr
      ((Bad.prescription h u s _ true (.inl ⟨rfl,rfl⟩)).mpr rfl)
    exact ⟨x,rx,e,(joint_cover h pq pt rx w a).mp z⟩
  · rintro ⟨x,rx,e,f⟩
    obtain ⟨V,s,a⟩ := Bad.specific_solution h u cp rr rx (iff_of_true e rfl)
    exact ⟨V,s,(joint_cover h pq pt rx w a).mpr f⟩
end Brief824.Run
