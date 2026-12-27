import FrameHull1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {V F N W U P H z p : M.obj}

def Column (M : ZFCModel.{0}) (z p : M.obj) :=
  ∀ Y x a i b, M.atPair Y z x → M.atPair p Y a → M.atPair a i b → b = x

theorem column_iff (cal : Calculus M X V F) (space : ∀ y, M.mem y W ↔ M.Map y N X)
    (hz : M.mem z N) (m : M.Map p W V) :
    Column M z p ↔ ∀ Y, M.mem Y W → ∀ i, M.mem i M.omega →
      M.app (M.app p Y) i = M.app Y z := by
  constructor
  · intro c Y hy i hi
    exact c _ _ _ _ _ (((space _).mp hy).2 _ hz).2 (m.2 _ hy).2
      (((cal.space _).mp (m.2 _ hy).1).2 i hi).2
  · intro c Y x a i b u v w
    have hy := (pair_domain m v).1
    have e := (space _).mp hy
    rw [← map_at m v] at w
    have n := (cal.space _).mp (m.2 _ hy).1
    rw [← map_at n w,← map_at e u]
    exact c _ hy _ (pair_domain n w).1

theorem constant_graph {a : M.obj} (A : M.obj) (ha : M.mem a X) :
    ∃ f, M.Map f A X ∧ ∀ i, M.mem i A → M.app f i = a := by
  obtain ⟨R,r⟩ := M.relate A X (M.env a) (fun s => s 1 = s 2) (by sets16410)
  exact ZFCModel.select r (fun _ _ => ⟨a,ha,rfl⟩)

theorem make_column (cal : Calculus M X V F) (space : ∀ y, M.mem y W ↔ M.Map y N X)
    (hz : M.mem z N) : ∃ p, M.Map p W V ∧ Column M z p := by
  obtain ⟨R,r⟩ := M.relate W V (M.env z)
    (fun s => ∀ x i b, M.atPair (s 0) (s 2) x → M.atPair (s 1) i b → b = x)
    (by sets16410)
  change M.Rel W V R (fun Y a => ∀ x i b, M.atPair Y z x → M.atPair a i b → b = x) at r
  obtain ⟨p,m,d⟩ := ZFCModel.select r (fun Y hy => by
    have my' := (space _).mp hy
    obtain ⟨a,n,t⟩ := constant_graph M.omega (my'.2 _ hz).1
    exact ⟨a,(cal.space _).mpr n,fun _ _ _ u v =>
      (map_at n v).symm.trans ((t _ (pair_domain n v).1).trans (map_at my' u))⟩)
  refine ⟨p,m,?_⟩
  intro Y x a i b e u v
  rw [← map_at m u] at v
  exact d _ (pair_domain m u).1 _ _ _ e v

structure FrameModel (M : ZFCModel.{0}) (X V F N W U H : M.obj) : Prop where
  witness : Witness M X V F N W U
  frame : ∀ p, M.mem p H → M.Map p W V
  small : M.AtMost H M.K
  columns : ∀ z, M.mem z N → ∃ p, M.mem p H ∧ Column M z p
  closed : FrameClosed M V F H

theorem frame_model (w : Witness M X V F N W U) (sf : M.AtMost F M.K)
    (sn : M.AtMost N M.K) : ∃ H, FrameModel M X V F N W U H := by
  obtain ⟨A,a⟩ := M.map_space W V
  obtain ⟨B,b⟩ := M.cut A (M.env N)
    (fun s => ∃ z, M.mem z (s 1) ∧ Column M z (s 0)) (by unfold Column; sets16410)
  change ∀ p, M.mem p B ↔ M.mem p A ∧ ∃ z, M.mem z N ∧ Column M z p at b
  have sub : M.sub B A := fun _ h => ((b _).mp h).1
  obtain ⟨R,r⟩ := M.relate B N (M.env N) (fun s => Column M (s 1) (s 0))
    (by unfold Column; sets16410)
  change M.Rel B N R (fun p z => Column M z p) at r
  have bound : M.AtMost B N := by
    apply disjoint_codes r (fun _ h => ((b _).mp h).2)
    intro p q z hp hq hz u v
    have m := (a _).mp (sub _ hp)
    have n := (a _).mp (sub _ hq)
    have c := w.calculus
    apply map_unique m n
    intro Y hy
    exact map_unique ((c.space _).mp (m.2 _ hy).1) ((c.space _).mp (n.2 _ hy).1)
      (fun i hi => ((column_iff c w.space hz m).mp u Y hy i hi).trans
        ((column_iff c w.space hz n).mp v Y hy i hi).symm)
  obtain ⟨H,s,t,y,k⟩ := close_frames w.calculus a sf (ZFCModel.trans bound sn) sub
  refine ⟨H,w,fun _ h => (a _).mp (t _ h),y,?_,k⟩
  intro z hz
  obtain ⟨p,m,e⟩ := make_column w.calculus w.space hz
  exact ⟨p,s _ ((b _).mpr ⟨(a _).mpr m,z,hz,e⟩),e⟩

end IU1796.History
