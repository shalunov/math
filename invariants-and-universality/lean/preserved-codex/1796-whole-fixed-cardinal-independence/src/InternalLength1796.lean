import SignedRows1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {s : ScalarSystem M} {o : Curve s} {c : AxisField s} {x y z W B F A d : M.obj}
variable {a b : MagnitudeCut s} {v u r : Vec s W}

theorem row_set (c : AxisField s) (o : Curve s) (W B : M.obj) : ∃ A d, RowSet c o W B A d := by
  obtain ⟨U,Y,u,q⟩ := readings c o W B
  obtain ⟨A,h⟩ := M.cut U (push s.R (M.env Y))
    (fun w => ∃ a, M.mem a (w 1) ∧ M.atPair (w 2) (w 0) a) (by sets16410)
  change ∀ x, M.mem x A ↔ M.mem x U ∧ ∃ a, M.mem a s.R ∧ M.atPair Y x a at h
  obtain ⟨T,t⟩ := M.relate A s.R (M.env Y)
    (fun w => M.atPair (w 2) (w 0) (w 1)) (by sets16410)
  change M.Rel A s.R T (M.atPair Y) at t
  obtain ⟨d,m,p⟩ := ZFCModel.select t (fun _ z => ((h _).mp z).2)
  have r (x) : M.mem x A ↔ ∃ a, ReadsLength c o W B x a := by
    rw [h,u]
    constructor
    · rintro ⟨g,a,ha,v⟩
      exact ⟨_,(q _ g ⟨a,ha⟩).mp v⟩
    rintro ⟨a,v,l,b⟩
    exact ⟨l.map,_,a.valid,(q _ l.map a).mpr ⟨v,l,b⟩⟩
  refine ⟨A,d,r,m,?_⟩
  intro x a k
  have j := (r _).mpr ⟨_,k⟩
  have z := (u _).mp ((h _).mp j).1
  exact congrArg MagnitudeCut.obj (((q _ z ⟨_,(m.2 _ j).1⟩).mp (p _ j)).unique k)

theorem RowSet.read (h : RowSet c o W B A d) (hx : M.mem x A) :
    ReadsLength c o W B x ⟨M.app d x,(h.2.1.2 _ hx).1⟩ := by
  obtain ⟨a,p⟩ := (h.1 _).mp hx
  exact (show a = ⟨M.app d x,(h.2.1.2 _ hx).1⟩ from MagnitudeCut.unique (h.2.2 x _ p).symm) ▸ p

theorem RowSet.map (h : RowSet c o W B A d) (hx : M.mem x A) : M.Map x W c.S := by
  obtain ⟨_,p,_⟩ := h.read hx
  exact p.map

theorem read_zero (o : Curve s) (B : M.obj) (m : M.Map x W c.S)
    (z : ∀ i, M.mem i W → M.app x i = c.group.id) : ReadsLength c o W B x 0 := by
  obtain ⟨v,p⟩ := vec_zero s W
  refine ⟨v,⟨m,fun _ hi => (p _ hi).trans ((c.mag_zero _).mpr (z _ hi)).symm⟩,?_⟩
  unfold Length
  rw [o.zero]
  refine ⟨?_,fun _ _ => val_zero _⟩
  intro w a _
  obtain ⟨u,t,k⟩ := score_read v w
  rw [← t,u.sum_zero (fun _ hi => by rw [k _ hi,p _ hi]; grind)]
  exact val_zero _

theorem read_inv (p : Captures c x v) (m : M.Map y W c.S)
    (t : ∀ i, M.mem i W → M.app y i = c.group.inverse (M.app x i)) : Captures c y v := by
  apply Captures.intro m
  intro i hi
  rw [p.raw _ hi,t _ hi]
  exact congrArg MagnitudeCut.obj (c.mag_inv (p.map.2 _ hi).1).symm

end IU1796.Lower
