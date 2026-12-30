import SharpPrefixAssignment

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel

namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U : V.obj}

/-- Peel the first value off a genuine ambient assignment. -/
theorem sharp_actual_em_assignment_tail {a : V.obj} (am : V.Map a V.omega U) :
    ∃ g, V.Map g V.omega U ∧ sharpAssignmentPush V g a (V.app a V.empty) := by
  obtain ⟨g,rel⟩ := V.relate V.omega U (V.env a)
    (fun s => ∃ j, j = V.succ (s 0) ∧ V.atPair (s 2) j (s 1))
    (by apply D.some; exact (D.succEq V 0 1).both (D.atPair V 6 0 2))
  change V.Rel V.omega U g (fun i y => ∃ j, j = V.succ i ∧ V.atPair a j y) at rel
  obtain ⟨gm,_⟩ := rel.map (fun i ih => by
    have h := am.2 _ (V.laws.infinity.1.2 i ih)
    refine ⟨_,h.1,⟨_,rfl,h.2⟩,?_⟩
    rintro y _ ⟨_,rfl,e⟩
    exact (map_at am e).symm)
  refine ⟨g,gm,(am.2 _ V.laws.infinity.1.1).2,?_⟩
  rintro i _ y ih rfl e
  obtain ⟨_,rfl,j⟩ := (rel.2 i y ih (pair_domain gm e).2).mp e
  exact j

/-- Every nonempty internally coded assignment stock closed under
single pushes realizes every internally finite prefix. The least bad
length is found in V, even if the model is externally ill-founded. -/
theorem sharp_actual_em_assignment_prefix
    {N J : V.obj} (full : ∀ a, V.mem a N ↔ V.Map a V.omega U)
    (env : ∀ a, V.mem a J → V.Map a V.omega U)
    (closure : ∀ a x, V.mem a J → V.mem x U → ∃ b, V.mem b J ∧ sharpAssignmentPush V a b x)
    (seed : ∃ a, V.mem a J) {n a : V.obj} (hn : V.mem n V.omega) (ha : V.mem a N) :
    ∃ b, V.mem b J ∧ sharpAssignmentAgree V n a b := by
  obtain ⟨Bad,rb⟩ := V.cut V.omega (push N (V.env J))
    (fun s => ∃ z, V.mem z (s 1) ∧ ¬ ∃ b, V.mem b (s 2) ∧ sharpAssignmentAgree V (s 0) z b)
    (by
      apply D.some
      apply (D.atom V 0 2).both
      apply D.neg
      apply D.some
      exact (D.atom V 0 4).both (sharp_assignment_agree_def V 2 1 0))
  change ∀ m, V.mem m Bad ↔ V.mem m V.omega ∧ ∃ z,
    V.mem z N ∧ ¬ ∃ b, V.mem b J ∧ sharpAssignmentAgree V m z b at rb
  refine Classical.byContradiction fun fail => ?_
  obtain ⟨m,mb,min⟩ := V.laws.foundation Bad (nonempty_set ((rb n).mpr ⟨hn,a,ha,fail⟩))
  obtain ⟨mo,z,zn,no⟩ := (rb m).mp mb
  apply no
  rcases V.pred m mo with rfl|⟨k,ko,rfl⟩
  · obtain ⟨b,bj⟩ := seed
    exact ⟨b,bj,fun _ _ h => (V.laws.empty_spec _ h).elim⟩
  · have zm := (full z).mp zn
    obtain ⟨g,gm,p⟩ := sharp_actual_em_assignment_tail zm
    have somePrefix : ∃ b, V.mem b J ∧ sharpAssignmentAgree V k g b := by
      refine Classical.byContradiction fun bad => ?_
      exact min _ ((V.mem_succ k k).mpr (.inr rfl)) ((rb k).mpr ⟨ko,g,(full g).mpr gm,bad⟩)
    obtain ⟨b,bj,ag⟩ := somePrefix
    obtain ⟨d,dj,q⟩ := closure _ _ bj (zm.2 _ V.laws.infinity.1.1).1
    have dm := env d dj
    refine ⟨d,dj,?_⟩
    intro i y im
    have io := V.omega_ord.1 _ mo _ im
    have eq : V.app z i = V.app d i := by
      rcases V.pred i io with rfl|⟨j,jo,rfl⟩
      · exact (map_at zm p.1).trans (map_at dm q.1).symm
      · have js := (V.mem_succ j j).mpr (.inr rfl)
        have jk : V.mem j k := ((V.mem_succ _ _).mp im).elim
          (fun sk => V.omega_ord.2.1 _ ko _ sk _ js) (fun e => e ▸ js)
        have gj := (gm.2 j jo).2
        exact (map_at zm (p.2 _ _ _ jo rfl gj)).trans
          (map_at dm (q.2 _ _ _ jo rfl ((ag _ _ jk).mp gj))).symm
    exact ⟨fun h => (eq.symm.trans (map_at zm h)) ▸ (dm.2 _ io).2,
      fun h => (eq.trans (map_at dm h)) ▸ (zm.2 _ io).2⟩

end IU13B2.Dyadic.InternalTree.Loom
