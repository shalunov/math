import IU8101ActualSections

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace ProductSpace
variable {B : ProductSpace M} {x y z : M.obj} {a b c n m : N M} {P Q : M.obj → Prop}
variable {I J U H K x' y' : M.obj}

variable {E : M.obj}
def Invariant (B : ProductSpace M) (E U : M.obj) :=
  ∀ x y, M.mem x B.Y → M.mem y B.Y →
    q M B.X E B.I x = q M B.X E B.I y → (M.mem x U ↔ M.mem y U)

/-- For bounded domains we use exactly the original finite product
chart. The ideal is defined in its equivalent piChart topology. -/
def Ergodic (B : ProductSpace M) (E : M.obj) :=
  ∀ U, (product M B.X B.Dm B.I).Borel ((product M B.X B.Dm B.I).test U) →
    B.Invariant E U → B.Small (fun z => M.mem z U) ∨ B.Small (fun z => ¬ M.mem z U)

theorem ergodic_empty (B : ProductSpace M) (h : ∀ i, ¬ M.mem i B.I) (E : M.obj) : B.Ergodic E := by
  intro U _ _
  have u (x) (hx : M.mem x B.Y) : x = B.center 0 :=
    On.ext ((mem_part _ _ _ _).mp hx).1 (B.center_spec 0).1 (fun i hi => (h i hi).elim)
  by_cases t : M.mem (B.center 0) U
  · exact .inr (small_empty _ fun x hx w => w ((u _ hx).symm ▸ t))
  exact .inl (small_empty _ fun x hx w => t ((u _ hx) ▸ w))

namespace Divides
variable (s : B.Divides I J)
include s

theorem merge_q (E : M.obj)
    (hx : M.mem x (B.block I).Y) (hy : M.mem y (B.block J).Y)
    (ux : M.mem x' (B.block I).Y) (uy : M.mem y' (B.block J).Y) :
    q M B.X E B.I (B.merge I x y) = q M B.X E B.I (B.merge I x' y') ↔
      q M B.X E I x = q M B.X E I x' ∧ q M B.X E J y = q M B.X E J y' := by
  have l := s.recover hx hy
  have r := s.recover ux uy
  constructor
  · intro e
    constructor
    · rw [← l.1,← r.1,q_rest s.sub,q_rest s.sub,e]
    rw [← l.2,← r.2,q_rest s.other,q_rest s.other,e]
  rintro ⟨u,v⟩
  rw [← l.1,← r.1,q_rest s.sub,q_rest s.sub] at u
  rw [← l.2,← r.2,q_rest s.other,q_rest s.other] at v
  apply On.ext (q_spec _ _ _ _ _).1 (q_spec _ _ _ _ _).1
  intro i hi
  by_cases h : M.mem i I
  · rw [← (rest_spec M I _).2 i h,u,(rest_spec _ _ _).2 i h]
  have j := (s.right _).mpr ⟨hi,h⟩
  rw [← (rest_spec M J _).2 i j,v,(rest_spec _ _ _).2 i j]

theorem fixed_borel (hx : M.mem x (B.block I).Y)
    (h : B.chart.Borel (B.chart.test U)) :
    (B.block J).chart.Borel (fun y => B.Sec I U x y.val) := by
  let f : Chart.Continuous (B.block J).chart B.chart :=
    ⟨fun y => ⟨_,s.pair hx y.property⟩,B.merge I x,fun v => B.mergeV I (V.const _) v,
      fun _ => rfl,fun _ k => ⟨k,fun _ v => s.near (s.first.diag hx k) v⟩⟩
  exact f.preimage h

theorem decision (h : B.chart.Borel (B.chart.test U)) (k : M.sub B.I (initial M n.v))
    (e : (B.block J).Ergodic E) (v : B.Invariant E U) (hx : M.mem x (B.block I).Y) :
    (B.block J).Small (B.Sec I U x) ∨ (B.block J).Small (fun y => ¬ B.Sec I U x y) := by
  obtain ⟨_,p⟩ := s.valid.2
  let C := (B.block J).chart
  let F := cut C (B.Sec I U x)
  have t := test_of_borel (C:=C) (P:=B.Sec I U x)
    (B.secD I (V.const _) (V.const _) (V.root M)) (s.fixed_borel hx h)
  have w (y) (hy : M.mem y (B.block J).Y) : M.mem y F ↔ B.Sec I U x y := cut_iff C t.1 ⟨y,hy⟩
  have j : M.sub J (initial M n.v) := fun i a => k _ (s.other i a)
  have f : C.Borel (C.test F) := fun S σ => ⟨_,t.2 S σ,fun _ => Iff.rfl⟩
  have l := e F ((bounded_chart p j _).mpr f) (fun y z hy hz eq =>
    (w y hy).trans ((v _ _ (s.pair hx hy) (s.pair hx hz)
      ((s.merge_q E hx hy hx hz).mpr ⟨rfl,eq⟩)).trans (w z hz).symm))
  exact l.imp (Small.congr w).mp (Small.congr (fun y hy => not_congr (w y hy))).mp

theorem ergodic (ad : AD M) (k : M.sub B.I (initial M n.v))
    (u : (B.block I).Ergodic E) (v : (B.block J).Ergodic E) : B.Ergodic E := by
  intro U b e
  obtain ⟨_,p⟩ := s.valid.2
  have h := (bounded_chart p k _).mp b
  obtain ⟨W,_,f,g,l⟩ := s.kuratowski_ulam ad h
  have a : M.sub I (initial M n.v) := fun i t => k _ (s.sub i t)
  have w : (B.block I).Invariant E W := by
    intro x y hx hy eq
    rw [g x hx,g y hy]
    exact not_congr (Small.congr fun z hz => e _ _ (s.pair hx hz) (s.pair hy hz)
      ((s.merge_q E hx hz hy hz).mpr ⟨eq,rfl⟩))
  rcases u W ((bounded_chart p a _).mpr f) w with t|t
  · exact .inl (not_not.mp fun z => (l.mp z) t)
  right
  apply (s.ku_bp ad (fun z => (z.mem (V.const U)).neg) (borel_bp s.valid ad h).neg).mpr
  apply t.mono
  intro x hx z r
  exact z ((s.decision h k v e hx).resolve_left ((g x hx).mp r))
end Divides
end ProductSpace
end IU8101.FO
