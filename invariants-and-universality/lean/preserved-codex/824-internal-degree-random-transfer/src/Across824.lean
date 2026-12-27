import SubstDegree824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {W : M.obj}
theorem absent_extra (d : Principal.dictionary M W) :
    ∃ z : Output M, produces z ∧ encoded h z ∧
      ∀ (c : Context M) (i : O M) (y : c.B.obj), real c.B y → realizes W c i y → z c i = y := by
  obtain ⟨b,rb,f⟩ := h.characteristic (.eq 0 0) (fun _ => M.empty)
  obtain ⟨z,rz,e,m⟩ := realize_matrix h (probe_code h d rb)
  refine ⟨z,rz,e,?_⟩
  intro c i y ry g
  apply c.j.outside.bit_ext (rz c i) ry
  have u (k : O c.B) : onBit c.B (z c i) k ↔ onBit c.B y k := by
    obtain ⟨n,rfl⟩ := Bad.onto c.j k
    exact (m c i n).symm.trans ((mat_ok h _ c i n).trans
      (probe_read h rb (fun l => (f _ l.property).mpr rfl) ry g n))
  exact fun n nn => u ⟨n,nn⟩

def equivalent (A : Sets.{u}) (x y : A.obj) := tle A x y ∧ tle A y x
def across (A : Sets.{u}) (p x r : A.obj) :=
  ∀ z, real A z → equivalent A x z → I A p z r

include h
theorem membership {p : M.obj} (cp : code M p) :
    coded (fun c : Context M => fun _ => I c.B (c.j.i p) c.x c.y) := by
  refine recode (at_fixed h (given h cp) (zero h)) ?_
  intro c _
  unfold atCode I
  change eval c.B (c.j.i p) c.x c.y (c.j.i M.empty) ↔ _
  rw [c.j.empty]

theorem across_code {p : M.obj} (cp : code M p) :
    coded (fun c : Context M => fun _ => across c.B (c.j.i p) c.x c.y) := by
  obtain ⟨W,d⟩ := Word.mark_table h
  obtain ⟨z,rz,v,u⟩ := absent_extra h d
  let X : Output M := fun c _ => c.x
  let Y : Output M := fun c _ => c.y
  have rx : produces X := fun c _ => c.rx
  have ry : produces Y := fun c _ => c.ry
  have e : encoded h X := repeated h (left_code h)
  have g : encoded h Y := repeated h (right_code h)
  have a := substitute h rx rz e v (computes_code h d)
  have b := substitute h rz rx v e (reducibility h)
  have t := substitute h rz ry v g (membership h cp)
  refine recode (every h (disj h (complement h (conj h a b)) t) (all_rel h)) ?_
  intro c _
  change (∀ k, True → ¬(realizes W c k (z c k) ∧ tle c.B c.x (z c k)) ∨
    I c.B (c.j.i p) (z c k) c.y) ↔ _
  constructor
  · intro s y r ⟨xy,yx⟩
    obtain ⟨i,m⟩ := (program_iff h d c y).mpr yx
    have eq := u c i y r m
    have f := s i trivial
    rw [eq] at f
    exact f.resolve_left (fun n => n ⟨m,xy⟩)
  · intro f i _
    apply Classical.or_iff_not_imp_left.mpr
    intro k
    obtain ⟨m,w⟩ := Classical.not_not.mp k
    exact f _ (rz c i) ⟨w,(program_iff h d c _).mp ⟨i,m⟩⟩

def absoluteness (M : Sets.{u}) (p q : M.obj) :=
  ∀ {B : Sets.{u}} (j : Inner M B) {x r : B.obj}, real B x → real B r →
    (I B (j.i q) x r ↔ across B (j.i p) x r)

theorem intersection {p : M.obj} (cp : code M p) : ∃ q, code M q ∧ absoluteness M p q := by
  obtain ⟨q,cq,e⟩ := export_code h (across_code h cp)
  refine ⟨q,cq,?_⟩
  intro B j x r rx rr
  have u := e ⟨B,j,x,r,rx,rr⟩ (zero h)
  change eval B (j.i q) x r (j.i M.empty) ↔ across B (j.i p) x r at u
  rw [j.empty] at u
  exact u

def same : Inner M M := ⟨h,h,id,fun _ _ => Iff.rfl,fun _ t _ => ⟨t,rfl⟩⟩
end Brief824.Degree
