import IU13BEmitGraph

/-! The tests can be applied to the actual internal finite restrictions.
The separated graph is closed and projects to precisely the output relation. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {e u v a b f n e' u' v' a' b' f' G : M.obj}

theorem finite_test (m : M.Map f M.omega M.omega) (hn : M.mem n M.omega)
    (pe : part M n e e') (pu : part M n u u') (pv : part M n v v')
    (pa : part M n a a') (pb : part M n b b')
    (mf : M.Map f' (M.succ n) M.omega) (sf : M.sub f' f) :
    Stage M e u v a b f n ↔ Stage M e' u' v' a' b' f' n := by
  have eq {x y} (p : part M n x y) : same M n x y := fun i hi =>
    ⟨fun t => (p _).mpr ⟨hi,t⟩,fun t => ((p _).mp t).2⟩
  have edge (i) (hi : M.mem i (M.succ n)) (z) : M.atPair f i z ↔ M.atPair f' i z := by
    have hi' := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) i hi
    have p := (mf.2 _ hi).2
    refine ⟨fun t => ?_,fun t => sf _ t⟩
    rw [← map_at m t,map_at m (sf _ p)]
    exact p
  exact ⟨fun h => stage_local h (eq pe) (eq pu) (eq pv) (eq pa) (eq pb) edge,fun h =>
    stage_local h (fun i l => (eq pe i l).symm) (fun i l => (eq pu i l).symm)
      (fun i l => (eq pv i l).symm) (fun i l => (eq pa i l).symm) (fun i l => (eq pb i l).symm)
      (fun i l z => (edge i l z).symm)⟩

theorem finite_test_iff (m : M.Map f M.omega M.omega) (hn : M.mem n M.omega) :
    Stage M e u v a b f n ↔
      ∃ e' u' v' a' b' f', part M n e e' ∧ part M n u u' ∧ part M n v v' ∧
        part M n a a' ∧ part M n b b' ∧ M.Map f' (M.succ n) M.omega ∧ M.sub f' f ∧
        Stage M e' u' v' a' b' f' n := by
  constructor
  · intro t
    obtain ⟨e',_,pe⟩ := truncate hn e
    obtain ⟨u',_,pu⟩ := truncate hn u
    obtain ⟨v',_,pv⟩ := truncate hn v
    obtain ⟨a',_,pa⟩ := truncate hn a
    obtain ⟨b',_,pb⟩ := truncate hn b
    obtain ⟨f',mf,sf⟩ := restrict_map m (M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn))
    exact ⟨_,_,_,_,_,_,pe,pu,pv,pa,pb,mf,sf,(finite_test m hn pe pu pv pa pb mf sf).mp t⟩
  · rintro ⟨_,_,_,_,_,_,pe,pu,pv,pa,pb,mf,sf,t⟩
    exact (finite_test m hn pe pu pv pa pb mf sf).mpr t

theorem Graph.unpack (h : Graph M G) (w : M.mem (record M e u v a b f) G) :
    real M e ∧ real M u ∧ real M v ∧ real M a ∧ real M b ∧ M.Map f M.omega M.omega ∧
      ∀ n, M.mem n M.omega → Stage M e u v a b f n := by
  obtain ⟨_,_,_,_,_,_,k,t⟩ := (h _).mp w
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := record_inj k
  exact t

theorem Graph.closed (h : Graph M G) (he : real M e) (hu : real M u) (hv : real M v)
    (ha : real M a) (hb : real M b) (m : M.Map f M.omega M.omega)
    (bad : ¬M.mem (record M e u v a b f) G) :
    ∃ n, M.mem n M.omega ∧ ∀ e' u' v' a' b' f',
      same M n e e' → same M n u u' → same M n v v' →
      same M n a a' → same M n b b' → extendsAt M (M.succ n) f f' →
      ¬M.mem (record M e' u' v' a' b' f') G := by
  obtain ⟨n,hn,t⟩ := emission_closed he hu hv ha hb m (fun w => bad ((h.read he hu hv ha hb m).mpr w))
  refine ⟨n,hn,?_⟩
  intro e' u' v' a' b' f' se su sv sa sb q w
  obtain ⟨i,j,k,l,r,s,_⟩ := h.unpack w
  exact t _ _ _ _ _ _ se su sv sa sb q ((h.read i j k l r s).mp w)

theorem Graph.projects (h : Graph M G) (he : real M e) (hu : real M u) (hv : real M v)
    (ha : real M a) (hb : real M b) :
    output M M.omega e u v a b ↔ ∃ f, M.mem (record M e u v a b f) G := by
  rw [output_iff he hu hv ha hb]
  constructor
  · rintro ⟨f,m,w⟩
    exact ⟨f,(h _).mpr ⟨_,_,_,_,_,_,rfl,he,hu,hv,ha,hb,m,w⟩⟩
  · rintro ⟨f,t⟩
    exact ⟨f,(h.unpack t).2.2.2.2.2⟩

end IU13B.ModelBT.Wadge.Projective
