import UnionBound16410

/-! Countable sequences at the fixed cardinal in an arbitrary GCH ground. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable (M : ZFCModel.{u})

theorem fixed_cof : M.Cofinality M.omegaOne M.K :=
  M.limit_cof _ _ ⟨M.laws.omegaOne_spec.1,.inr M.laws.omegaOne_spec.2.1⟩
    M.regular_one M.laws.K_spec

theorem bounded_sequences (f : M.obj) (hf : M.Map f M.omega M.K) :
    ∃ i, M.mem i M.K ∧ M.Map f M.omega i := by
  apply Classical.byContradiction
  intro no
  apply M.fixed_cof.2.2 M.omega M.laws.omegaOne_spec.2.1
  refine ⟨f,hf,?_⟩
  intro i hi
  apply Classical.byContradiction
  intro none
  apply no
  refine ⟨i,hi,hf.1,?_⟩
  intro n hn
  have h := hf.2 _ hn
  refine ⟨?_,h.2⟩
  rcases M.laws.K_spec.1.1.1.2.2 _ _ hi h.1 with e|e|e
  · exact (none ⟨n,hn,.inl e⟩).elim
  · exact (none ⟨n,hn,.inr e⟩).elim
  · exact e

theorem ground_sequences (gch : M.GCH) : M.CountablePower M.K := by
  have hk := M.laws.K_spec.1
  obtain ⟨F,hF⟩ := M.map_space M.omega M.K
  refine ⟨F,hF,antisymm ?_ (M.constants hF)⟩
  obtain ⟨r,hr⟩ := M.relate M.K F (M.env M.omega)
    (fun s => M.Map (s 1) (s 2) (s 0)) (by sets16410)
  change M.Rel M.K F r (fun i f => M.Map f M.omega i) at hr
  apply cover_bound (r := r) hk (M.refl_bound M.K)
  · intro f hf
    obtain ⟨i,hi,t⟩ := M.bounded_sequences f ((hF _).mp hf)
    exact ⟨i,hi,(hr.2 _ _ hi hf).mpr t⟩
  · intro i hi B e
    obtain ⟨a,ha,inf,_,cof⟩ := M.aleph_cofinal _ _
      ⟨M.laws.omegaOne_spec.1,.inr M.laws.omegaOne_spec.2.1⟩ M.laws.K_spec
    obtain ⟨j,hj,lt⟩ := cof _ hi
    have c := inf j hj
    obtain ⟨C,hC⟩ := M.cartesian (M.app a j) (M.app a j)
    have sub : M.sub B (M.power C) := by
      intro f h
      obtain ⟨hf,p⟩ := (e _).mp h
      have q := (hr.2 _ _ hi hf).mp p
      apply (M.laws.power_spec _ _).mpr
      intro z hz
      obtain ⟨n,hn,t⟩ := q.1 _ hz
      have u : M.mem n (M.app a j) :=
        c.2.elim (fun eq => eq.symm ▸ hn) (fun v => c.1.1.1 _ v _ hn)
      exact (hC _).mpr ⟨n,_,u,c.1.1.1 _ lt _ (q.2 _ hn).1,t⟩
    obtain ⟨d,next,hd⟩ := gch _ c
    have bound : M.sub d M.K :=
      (next.2.2 _ hk.1 (ha.2 _ hj).1).elim
        (fun t => t.symm ▸ (show M.sub M.K M.K from fun _ h => h)) (hk.1.1.1 _)
    exact trans (sub_bound sub) (trans (power_mono (square c hC))
      (trans (small_of_equinum hd) (sub_bound bound)))

end IU16410.ZFCModel
