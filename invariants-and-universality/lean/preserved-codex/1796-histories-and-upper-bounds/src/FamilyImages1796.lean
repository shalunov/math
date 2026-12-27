import MetricRoster1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- Replacement on the model's actual formula language, with counting. -/
theorem count_image (I : M.obj) (s : Nat → M.obj) (P : (Nat → M.obj) → Prop)
    (d : M.D P) (shift : M.D (fun u => P (push (u 0) (push (u 1) (fun i => u (i+5))))))
    (ok : ∀ i, M.mem i I → ∃ y, P (push y (push i s)) ∧
      ∀ z, P (push z (push i s)) → z = y) :
    ∃ Z, M.AtMost Z I ∧ ∀ y, M.mem y Z ↔ ∃ i, M.mem i I ∧ P (push y (push i s)) := by
  obtain ⟨p,h⟩ := d
  obtain ⟨Z,z⟩ := M.laws.replacement p s I (fun i hi => by
    obtain ⟨y,b,j⟩ := ok _ hi
    exact ⟨y,(h _).mpr b,fun w k => j w ((h _).mp k)⟩)
  have r (y) : M.mem y Z ↔ ∃ i, M.mem i I ∧ P (push y (push i s)) :=
    (z y).trans (exists_congr (fun i => and_congr_right fun _ => h _))
  obtain ⟨R,u⟩ := M.relate Z I s P shift
  refine ⟨Z,disjoint_codes u (fun y hy => (r _).mp hy) ?_,r⟩
  intro y v i _ _ hi c b
  obtain ⟨a,_,k⟩ := ok _ hi
  exact (k _ c).trans (k _ b).symm

/-- The set itself consists of the actual operation and topology tuples. -/
def GroupList (M : ZFCModel.{0}) (Z : M.obj) (cl : GroupCode M → M.obj → Prop) :=
  (∀ z, M.mem z Z → ∃ H : GroupCode M, ∃ t, z = diagram H t ∧ cl H t) ∧
  (∀ (G : GroupCode M) s, cl G s →
    ∃ H : GroupCode M, ∃ t f, M.mem (diagram H t) Z ∧ TopEmbedding G H s t f)

def GroupUpper (M : ZFCModel.{0}) (cl : GroupCode M → M.obj → Prop) :=
  ∃ Z, M.AtMost Z (M.power M.K) ∧ GroupList M Z cl

def MetricClass (M : ZFCModel.{0}) (cl : GroupCode M → Prop) (H : GroupCode M) (t : M.obj) :=
  Metrizable H t ∧ WeightLE H t M.K ∧ cl H

def Retop (M : ZFCModel.{0}) (T z y : M.obj) :=
  ∃ A m e i d t, Components M z A m e i d ∧ M.atPair T z t ∧ Components M y A m e i t

theorem retop {T Z B y d} (H : GroupCode M) (t : M.Map T Z B) (j : M.mem (diagram H d) Z) :
    Retop M T (diagram H d) y ↔ y = diagram H (M.app T (diagram H d)) := by
  constructor
  · rintro ⟨A,m,e,i,b,v,c,r,f⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj (components_iff.mp c)
    rw [map_at t r]
    exact components_iff.mp f
  · rintro rfl
    exact ⟨_,_,_,_,_,_,components_iff.mpr rfl,(t.2 _ j).2,components_iff.mpr rfl⟩

end IU1796.History
