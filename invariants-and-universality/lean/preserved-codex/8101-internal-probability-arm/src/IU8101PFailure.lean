import IU8101PMiss
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R E T B K I x μ ν U G : M.obj}

def pullQ (M : Model.{u}) (X E K U : M.obj) := back M (Part M X K) (q M X E K) U

theorem q_internal (X E K : M.obj) : Internal M (q M X E K) :=
  fun v => qV (V.const _) (V.const _) (V.const _) v

theorem pullQ_spec (X E K U z : M.obj) :
    M.mem z (pullQ M X E K U) ↔ M.mem z (Part M X K) ∧ M.mem (q M X E K z) U :=
  back_spec (q_internal _ _ _) _ _ _

theorem event_join {B : Chart M} (g : ∀ i : N M, Event B (read M G i.v)) :
    ∃ W, Event B W ∧ Joins M G W := by
  have t : Test B (fun z => ∃ i : N M, M.mem z (read M G i.v)) :=
    test_ex (fun i v => v.mem ((V.const G).rd i.v))
      (fun i => test_of_borel ((V.root M).mem (V.const _)) (g i).2)
  refine ⟨_,event_cut t,fun x => (Chart.part_spec t.1 x).trans ?_⟩
  exact ⟨And.right,fun y => ⟨by obtain ⟨i,u⟩ := y;exact (g i).1 _ u,y⟩⟩

theorem null_cover (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : M.sub I M.omega) (m : ProductLaw M X Dm μ I ν)
    (g : ∀ i : N M, Event (piChart M X Dm I) (read M G i.v))
    (z : ∀ i : N M, read M ν (read M G i.v) = M.empty)
    (e : Event (piChart M X Dm I) U)
    (cov : ∀ x, M.mem x U → ∃ i : N M, M.mem x (read M G i.v)) : read M ν U = M.empty := by
  obtain ⟨W,w,u⟩ := event_join g
  apply pi_null_sub p a m.1 e w (fun x v => (u x).mpr (cov x v))
  by_contra y
  obtain ⟨i,r⟩ := (pi_union_positive ad p s a m g w u).mp ((positive_iff _).mpr y)
  exact (positive_iff _).mp r (z i)

theorem failure_frozen_null (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν) (a : M.sub I K)
    {n : N M} (k : M.sub K (initial M n.v))
    (erg : ∀ i : N M, M.mem i.v K → ¬ M.mem i.v I → RowErgodic M X Dm E μ i)
    (b : Event (piChart M X Dm I) B) (t : Event (piChart M X Dm K) T)
    (pos : ∀ r, M.mem r B → PositiveCut M (read M ν (frozen M X I (cylinder M X K T) r)))
    (e : Event (piChart M X Dm K) (pullQ M X E K U))
    (l : ∀ u, M.mem u (Q M X E K) → (M.mem u U ↔ ¬ Pass M X E I K B T u))
    (hx : M.mem x (Part M X I)) :
    read M ν (frozen M X I (cylinder M X K (pullQ M X E K U)) x) = M.empty := by
  have p := c.codes
  have d : M.sub K M.omega := fun _ y => prefix_sub n _ (k _ y)
  have r : M.sub I M.omega := fun _ y => d _ (a _ y)
  have g := failures_event ad c a k b t
  obtain ⟨_,F,_,f,_⟩ := named_exists ad c (n:=n) (I:=I) (fun _ y => k _ (a _ y))
  let W := cylinder M X K (failuresAt M X E I K B T)
  let H := tab M M.omega fun i => frozen M X I W (read M (read M F i) x)
  have w (i : N M) : read M H i.v = frozen M X I W (read M (read M F i.v) x) :=
    (tab_spec _ (frozenV X I W (((V.const F).rd (V.root M)).rd (V.const x)))).2 _ i.ok
  have v (i : N M) := ((f.2.2 x hx _).mpr ⟨i,rfl⟩).1
  have o : M.sub M.omega M.omega := fun _ y => y
  apply null_cover (G:=H) ad p s o m _ _ (frozen_event p r (cylinder_event d e) hx)
  · intro y u
    rw [frozen_spec,cylinder,back_spec (rest_internal _ _),pullQ_spec] at u
    obtain ⟨hy,_,_,q0⟩ := u
    have k' := patch_window a d hx hy
    have fail := (l _ (q_mem k'.1)).mp q0
    by_contra no
    apply fail
    intro z hz eq hb
    rw [←q_rest a,k'.2] at eq
    obtain ⟨i,eqi⟩ := (f.2.2 x hx z).mp ⟨hz,eq.symm⟩
    have qz := patch_window a d hz hy
    have eq' : q M X E K (rest M K (patch M I y z)) = q M X E K (rest M K (patch M I y x)) := by
      apply (q_eq c.family d qz.1 k'.1).mpr
      intro j hj
      rw [(rest_spec _ _ _).2 j hj,(rest_spec _ _ _).2 j hj,(patch_spec _ _ _ _).2 _ (d _ hj),
        (patch_spec _ _ _ _).2 _ (d _ hj)]
      by_cases hj' : M.mem j I
      · rw [ite_eq_left hj',ite_eq_left hj']
        exact (q_eq c.family r hz hx).mp eq _ hj'
      rw [ite_eq_right hj',ite_eq_right hj']
      exact (c.family.2.2 _ (d _ hj)).1 _ (((mem_part _ _ _ _).mp hy).2 _ (d _ hj))
    have sat : Sat M X (hold M X E I) K T (rest M K (patch M I y z)) := by
      by_contra miss
      apply no
      refine ⟨i,?_⟩
      rw [w,eqi,frozen_spec]
      unfold W
      rw [cylinder,back_spec (rest_internal _ _),g.2,Miss,qz.2]
      exact ⟨hy,(patch_any r hy hz).1,qz.1,hb,miss⟩
    obtain ⟨j,hj,qj,tj⟩ := sat
    have y' := (hold_eq c a d qz.1 hj).mp qj
    exact ⟨j,hj,y'.1.symm.trans eq',y'.2.symm.trans qz.2,tj⟩
  · intro i
    rw [w]
    exact frozen_event p r (cylinder_event d g.1) (v i)
  intro i
  rw [w]
  exact failure_null_at ad c s m a k erg b t (v i) (pos _)

theorem probability_failure_cylinder (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν) (a : M.sub I K)
    {n : N M} (k : M.sub K (initial M n.v))
    (erg : ∀ i : N M, M.mem i.v K → ¬ M.mem i.v I → RowErgodic M X Dm E μ i)
    (b : Event (piChart M X Dm I) B) (t : Event (piChart M X Dm K) T)
    (pos : ∀ r, M.mem r B → PositiveCut M (read M ν (frozen M X I (cylinder M X K T) r))) :
    ∃ U, M.sub U (Q M X E K) ∧
      (∀ u, M.mem u (Q M X E K) → (M.mem u U ↔ ¬ Pass M X E I K B T u)) ∧
      Event (piChart M X Dm K) (pullQ M X E K U) ∧
      Event (piChart M X Dm M.omega) (cylinder M X K (pullQ M X E K U)) ∧
      read M ν (cylinder M X K (pullQ M X E K U)) = M.empty ∧
      ∀ H, M.sub H I → ∀ x, M.mem x (Part M X H) →
        read M ν (frozen M X H (cylinder M X K (pullQ M X E K U)) x) = M.empty := by
  have p := c.codes
  have d : M.sub K M.omega := fun _ y => prefix_sub n _ (k _ y)
  have r : M.sub I M.omega := fun _ y => d _ (a _ y)
  have j : M.sub I (initial M n.v) := fun _ y => k _ (a _ y)
  obtain ⟨Y,u,l,w,_⟩ := failure_cylinder ad c a k ((bounded_chart p j _).mpr b.2)
    ((bounded_chart p k _).mpr t.2)
  have e : Event (piChart M X Dm K) (pullQ M X E K Y) := by
    have y := (bounded_chart p k _).mp w
    refine ⟨fun _ g => ((pullQ_spec _ _ _ _ _).mp g).1,fun S σ => ?_⟩
    obtain ⟨L,v,f⟩ := y S σ
    exact ⟨L,v,fun z => (f z).trans ((pullQ_spec _ _ _ _ _).trans (and_iff_right z.property)).symm⟩
  have v := cylinder_event d e
  have y := fun x hx => failure_frozen_null ad c s m a k erg b t pos e l (x:=x) hx
  exact ⟨Y,u,l,e,v,all_frozen_null ad p s r m v y,
    fun _ o _ z => earlier_frozen_null ad p s r m v y o z⟩

end IU8101.FO.Probability
