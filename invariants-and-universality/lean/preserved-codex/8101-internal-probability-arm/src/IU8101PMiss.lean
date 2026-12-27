import IU8101PFreeze
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R E T B K I x μ ν : M.obj}

def failuresAt (M : Model.{u}) (X E I K B T : M.obj) :=
  Chart.part M (Part M X K) (Miss M X E I K B T)

theorem failures_event (ad : AD M) (c : CBER M X Dm C R E) (a : M.sub I K)
    {n : N M} (k : M.sub K (initial M n.v))
    (b : Event (piChart M X Dm I) B) (t : Event (piChart M X Dm K) T) :
    Event (piChart M X Dm K) (failuresAt M X E I K B T) ∧
    ∀ z, M.mem z (failuresAt M X E I K B T) ↔ M.mem z (Part M X K) ∧ Miss M X E I K B T z := by
  have d : M.sub I (initial M n.v) := fun _ h => k _ (a _ h)
  have w := miss_test ad c a k ((bounded_chart c.codes d _).mpr b.2) ((bounded_chart c.codes k _).mpr t.2)
  have e := event_cut w
  exact ⟨⟨e.1,(bounded_chart c.codes k _).mp e.2⟩,Chart.part_spec w.1⟩

theorem patch_window (a : M.sub I K) (k : M.sub K M.omega) (hx : M.mem x (Part M X I))
    {z : M.obj} (hz : M.mem z (Part M X M.omega)) :
    M.mem (rest M K (patch M I z x)) (Part M X K) ∧ rest M I (rest M K (patch M I z x)) = x := by
  have b := patch_any (I:=I) (fun _ u => k _ (a _ u)) hz hx
  exact ⟨rest_mem k b.1,(rest_rest a _).trans b.2⟩

theorem window_agree (c : CBER M X Dm C R E) (a : M.sub I K) {n : N M} (k : M.sub K (initial M n.v))
    (hx : M.mem x (Part M X I)) {y z : M.obj} (hy : M.mem y (Part M X M.omega))
    (hz : M.mem z (Part M X M.omega))
    (w : ∀ i : N M, i < n → M.mem i.v (ClopenDiff M K I) →
        M.atPair (read M E i.v) (read M y i.v) (read M z i.v)) :
    q M X (hold M X E I) K (rest M K (patch M I y x)) =
      q M X (hold M X E I) K (rest M K (patch M I z x)) := by
  have d : M.sub K M.omega := fun _ t => prefix_sub n _ (k _ t)
  have r := patch_window a d hx hy
  have v := patch_window a d hx hz
  apply (hold_eq c a d r.1 v.1).mpr
  refine ⟨(q_eq c.family d r.1 v.1).mpr ?_,r.2.trans v.2.symm⟩
  intro j hj
  rw [(rest_spec _ _ _).2 j hj,(rest_spec _ _ _).2 j hj,(patch_spec _ _ _ _).2 _ (d _ hj),
    (patch_spec _ _ _ _).2 _ (d _ hj)]
  by_cases h : M.mem j I
  · rw [ite_eq_left h,ite_eq_left h]
    exact (c.family.2.2 _ (d _ hj)).1 _ (((mem_part _ _ _ _).mp hx).2 _ h)
  rw [ite_eq_right h,ite_eq_right h]
  let i : N M := ⟨j,d _ hj⟩
  exact w i ((lt_prefix n i).mp (k _ hj)) ((clopenDiff_spec _ _ _).mpr ⟨hj,h⟩)

theorem failure_null_at (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν) (a : M.sub I K)
    {n : N M} (k : M.sub K (initial M n.v))
    (erg : ∀ i : N M, M.mem i.v K → ¬ M.mem i.v I → RowErgodic M X Dm E μ i)
    (b : Event (piChart M X Dm I) B) (t : Event (piChart M X Dm K) T)
    (hx : M.mem x (Part M X I))
    (pos : M.mem x B → PositiveCut M (read M ν (frozen M X I (cylinder M X K T) x))) :
    read M ν (frozen M X I (cylinder M X K (failuresAt M X E I K B T)) x) = M.empty := by
  have p := c.codes
  have d : M.sub K M.omega := fun _ y => prefix_sub n _ (k _ y)
  have r : M.sub I M.omega := fun _ y => d _ (a _ y)
  have g := failures_event ad c a k b t
  let W := frozen M X I (cylinder M X K (failuresAt M X E I K B T)) x
  have e : Event (piChart M X Dm M.omega) W := frozen_event p r (cylinder_event d g.1) hx
  have w (y : M.obj) : M.mem y W ↔ M.mem y (Part M X M.omega) ∧
      M.mem x B ∧ ¬ Sat M X (hold M X E I) K T (rest M K (patch M I y x)) := by
    rw [frozen_spec,cylinder,back_spec (rest_internal _ _),g.2]
    apply and_congr_right
    intro hy
    have v := patch_window a d hx hy
    rw [and_iff_right (patch_any r hy hx).1,and_iff_right v.1,Miss,v.2]
  have l : Localized M X E (ClopenDiff M K I) W n := by
    intro y z hy hz q
    rw [w,w,and_iff_right hy,and_iff_right hz,Sat,Sat,window_agree c a k hx hy hz q]
  have u := localized_zero ad c s m (K:=ClopenDiff M K I)
    (fun i j => erg i ((clopenDiff_spec _ _ _).mp j).1 ((clopenDiff_spec _ _ _).mp j).2) n W e l
  apply u.resolve_right
  intro full
  have o : M.sub M.omega M.omega := fun _ j => j
  have cn := (pi_full_iff p o m.1 e).mp full
  by_cases j : M.mem x B
  · apply (positive_iff _).mp (pos j)
    apply pi_null_sub p o m.1 (frozen_event p r (cylinder_event d t) hx)
      (diff_event (whole_event _ _ _) e) _ cn
    intro y
    rw [frozen_spec,cylinder,back_spec (rest_internal _ _),clopenDiff_spec,w]
    exact fun l' => ⟨l'.1,fun f => f.2.2 ⟨_,rest_mem d l'.2.1,rfl,l'.2.2⟩⟩
  have q : W = M.empty := M.ext _ _ fun y =>
    (w _).trans (iff_of_false (fun u' => j u'.2.1) (M.empty_spec _))
  rw [q,m.1.empty] at full
  exact zero_cut_ne_one M full

end IU8101.FO.Probability
