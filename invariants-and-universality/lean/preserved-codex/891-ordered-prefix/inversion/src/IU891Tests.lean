import IU891Dense
import IU891Null

/-! First inversion in the proof of inv:t:mixed. Both events are internal
sets. One is full when a degree block precedes category. The other is full
after each fixed prefix, when category has already been determined. -/
open IU16410 IU823FO IU881 Classical
noncomputable section
namespace IU891
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

def targetSpace (M : Model.{u}) (J : M.obj) := cross M (vectors M J) (IU882.Q M)
def sourceSpace (M : Model.{u}) (P I : M.obj) := cross M P (vectors M I)

def goodTarget (M : Model.{u}) (J j : M.obj) :=
  IU881.cut M (targetSpace M J) fun w =>
    Align M (read M (first M w) j) (second M w)

def goodSource (M : Model.{u}) (P I i h : M.obj) :=
  IU881.cut M (sourceSpace M P I) fun w =>
    ¬ Align M (read M (second M w) i) (read M h (first M w))

theorem target_spec (J j w : M.obj) :
    M.mem w (goodTarget M J j) ↔
      M.mem w (targetSpace M J) ∧ Align M (read M (first M w) j) (second M w) :=
  mem_cut _ (alignD ((IU881.firstV (V.root M)).rd (V.const _)) (secondV (V.root M))) _

theorem source_spec (P I i h w : M.obj) :
    M.mem w (goodSource M P I i h) ↔ M.mem w (sourceSpace M P I) ∧
      ¬ Align M (read M (second M w) i) (read M h (first M w)) :=
  mem_cut _ (alignD ((secondV (V.root M)).rd (V.const _))
    ((V.const _).rd (IU881.firstV (V.root M)))).neg _

theorem target_sub (J j : M.obj) : M.sub (goodTarget M J j) (targetSpace M J) :=
  fun _ hw => ((target_spec _ _ _).mp hw).1

theorem source_sub (P I i h : M.obj) :
    M.sub (goodSource M P I i h) (sourceSpace M P I) :=
  fun _ hw => ((source_spec _ _ _ _ _).mp hw).1

theorem category_section {J j : M.obj} (hj : M.mem j J) (b : M.obj) (z : Real M) :
    IU882.Comeager M (fun y =>
      M.mem (M.ordered (vector M J b z) (IU882.cls y)) (goodTarget M J j)) := by
  obtain ⟨O,d,g⟩ := residual_align (join (view M (read M b j)) (row M z (asN M j)))
  refine ⟨O,d,fun y hy => (target_spec _ _ _).mpr
    ⟨in_cross (vector_in _ _ _) ((IU882.q_spec _).mpr ⟨y,rfl⟩),?_⟩⟩
  rw [fst_pair,snd_pair,vector_get b z hj]
  exact g y hy

theorem full_target {J j : M.obj} (hj : M.mem j J) (b : M.obj) :
    Fair M (fun z => IU882.Comeager M (fun y =>
      M.mem (M.ordered (vector M J b z) (IU882.cls y)) (goodTarget M J j))) :=
  (fair_true M).mono fun z _ => category_section hj b z

/-- The raw comparison is uniform in the candidate output degree. -/
theorem raw_obstruction (q : M.obj) (hq : M.mem q (IU882.Q M)) (i : N M) :
    Fair M (fun z => ∀ d, Align M d q → ¬ below M (degree (row M z i)) d) := by
  obtain ⟨t,rfl⟩ := (IU882.q_spec q).mp hq
  apply (fair_avoids t i).mono
  intro z miss d align le
  exact miss (align _ t le ((IU882.cls_spec _ _).mpr ⟨t,rfl,IU882.E0.refl t⟩))

theorem full_source {P I i h : M.obj} (hi : M.mem i I)
    (hh : Maps M P (IU882.Q M) h) (a : M.obj) (p : M.obj) (hp : M.mem p P) :
    Fair M (fun z => M.mem (M.ordered p (vector M I a z)) (goodSource M P I i h)) := by
  apply (raw_obstruction _ (hh.2 _ hp) (asN M i)).mono
  intro z hz
  refine (source_spec _ _ _ _ _).mpr ⟨in_cross hp (vector_in _ _ _),?_⟩
  rw [fst_pair,snd_pair,vector_get a z hi]
  exact fun g => hz _ g ((below_deg _ _).mpr (join_r _ _))

theorem incompatible {P I i h J j s t : M.obj}
    (hs : M.mem s (goodSource M P I i h)) (ht : M.mem t (goodTarget M J j))
    (same : second M t = read M h (first M s)) :
    ¬ below M (read M (second M s) i) (read M (first M t) j) := by
  intro le
  have u := ((target_spec _ _ _).mp ht).2
  rw [same] at u
  exact ((source_spec _ _ _ _ _).mp hs).2 fun v r hv hr =>
    u v r (below_trans hv le) hr

end IU891
