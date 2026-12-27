import CubeStep1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

structure LeftBasis (t b : M.obj) : Prop where
  map : M.Map b M.omega t
  unit : ∀ i, M.mem i M.omega → M.mem G.id (M.app b i)
  initial : M.app b M.empty = G.carrier
  step : ∀ i, M.mem i M.omega → M.sub (M.app b (M.succ i)) (M.app b i) ∧
    CubeInto G (M.app b (M.succ i)) (M.app b i)
  basis : ∀ U, Neighborhood G t U → ∃ i, M.mem i M.omega ∧ M.sub (M.app b i) U

theorem left_basis (a : Metrizable G t) : ∃ b, LeftBasis G t b := by
  obtain ⟨R,refines⟩ := a.atUnit
  obtain ⟨N,hn⟩ := M.cut t (M.env G.id) (fun s => M.mem (s 1) (s 0)) (by sets16410)
  change ∀ U, M.mem U N ↔ Neighborhood G t U at hn
  obtain ⟨P,hp⟩ := M.cartesian M.omega N
  obtain ⟨f,mf,next⟩ := step_function G a.toGroupTopology hn hp R
  have zero := (hn _).mpr ⟨a.univ,G.unit_mem⟩
  obtain ⟨u,mu,h⟩ := M.iterate mf ((hp _).mpr ⟨_,_,M.laws.infinity.1.1,zero,rfl⟩)
  have start : M.app u M.empty = M.ordered M.empty G.carrier := map_at mu h.1
  have rows : ∀ i, M.mem i M.omega → ∃ U, M.mem U N ∧ M.app u i = M.ordered i U := by
    have run : ∀ i, M.mem i M.omega →
        ∃ U z, M.mem U N ∧ M.atPair u i z ∧ z = M.ordered i U := by
      refine M.induct (push N (M.env u)) (fun s => ∃ U z, M.mem U (s 1) ∧
        M.atPair (s 2) (s 0) z ∧ z = M.ordered (s 0) U) (by sets16410)
        ⟨_,_,zero,h.1,rfl⟩ ?_
      rintro i hi ⟨U,z,hu,iz,eq⟩
      change z = M.ordered i U at eq
      change M.atPair u i z at iz
      obtain ⟨V,hv,e,_⟩ := next _ U hi hu
      have v := M.run_eval mf mu h i hi
      rw [map_at mu iz,eq,e] at v
      exact ⟨V,_,hv,(mu.2 _ (M.laws.infinity.1.2 _ hi)).2,v⟩
    intro i hi
    obtain ⟨U,z,hu,iz,e⟩ := run i hi
    exact ⟨U,hu,(map_at mu iz).trans e⟩
  obtain ⟨Q,q⟩ := M.relate M.omega N (M.env u)
    (fun s => ∃ z, M.atPair (s 2) (s 0) z ∧ z = M.ordered (s 0) (s 1)) (by sets16410)
  obtain ⟨b,mb,c⟩ := ZFCModel.select q (fun i hi => by
    obtain ⟨U,hu,e⟩ := rows _ hi
    exact ⟨U,hu,_,(mu.2 i hi).2,e⟩)
  have key (i) (hi : M.mem i M.omega) : M.app u i = M.ordered i (M.app b i) := by
    obtain ⟨_,p,e⟩ := c i hi
    exact (map_at mu p).trans e
  have shrinkAt (i) (hi : M.mem i M.omega) :
      Advance M N R G.mul i (M.app b i) (M.app b (M.succ i)) := by
    obtain ⟨V,_,e,adv⟩ := next i _ hi (mb.2 _ hi).1
    have row := M.run_eval mf mu h i hi
    rw [key i hi,key _ (M.laws.infinity.1.2 _ hi),e] at row
    exact (ordered_inj row).2.symm ▸ adv
  have n (i) (hi : M.mem i M.omega) := (hn _).mp (mb.2 i hi).1
  refine ⟨b,⟨mb.1,fun i hi => ⟨(n i hi).1,(mb.2 i hi).2⟩⟩,fun i hi => (n i hi).2,
    (ordered_inj ((key _ M.laws.infinity.1.1).symm.trans start)).2,?_,?_⟩
  · intro i hi
    have bsub := a.subsets _ (n _ (M.laws.infinity.1.2 _ hi)).1
    exact ⟨(shrinkAt _ hi).1,((advance_iff G bsub).mp (shrinkAt _ hi)).2.2⟩
  · intro U hu
    obtain ⟨i,V,hi,hv,ev,v,u⟩ := refines U hu.1 hu.2
    exact ⟨_,M.laws.infinity.1.2 _ hi,fun x hx =>
      v x ((shrinkAt _ hi).2.1 V ((hn _).mpr ⟨hv,ev⟩) u x hx)⟩

/-- Decrease at all internal indices, including nonstandard ones. -/
theorem after_level {b : M.obj} (B : LeftBasis G t b) {i j : M.obj}
    (hj : M.mem j M.omega) (ij : M.mem i j) :
    M.sub (M.app b j) (M.app b (M.succ i)) := by
  have all : ∀ n, M.mem n M.omega → ∀ r s U V, M.mem r n → s = M.succ r →
      M.atPair b s U → M.atPair b n V → M.sub V U := by
    refine M.induct (M.env b) (fun v => ∀ r s U V, M.mem r (v 0) → s = M.succ r →
      M.atPair (v 1) s U → M.atPair (v 1) (v 0) V → M.sub V U) (by sets16410) ?_ ?_
    · exact fun r _ _ _ h => (M.laws.empty_spec r h).elim
    · intro n hn ih r s U V rn eq su nv
      rcases (M.mem_succ n r).mp rn with lt | e
      · have sub := ih r s U _ lt eq su (B.map.2 _ hn).2
        rw [← map_at B.map nv]
        exact fun x hx => sub x ((B.step _ hn).1 _ hx)
      · change s = M.succ r at eq
        subst r s
        have same : V = U := (map_at B.map nv).symm.trans (map_at B.map su)
        exact fun x hx => same ▸ hx
  exact all _ hj _ _ _ _ ij rfl
    (B.map.2 _ (M.laws.infinity.1.2 _ (M.omega_ord.1 _ hj _ ij))).2 (B.map.2 _ hj).2

end IU1796.Ground
