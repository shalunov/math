import InternalMissingColors16410

/-! The actual omitted bipartite graph on the two original omega2 axes
in the fixed singular-continuum model. This bundles the checked bit-row
reduction with the genuine internal missing-color table. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4900000

namespace IU16410.CentralPool
open ZFCModel
variable {M : ZFCModel.{0}}

private theorem map_composition {A B C f g : M.obj} (fm : M.Map f A B) (gm : M.Map g B C) :
    ∃ r, M.Map r A C ∧ ∀ x, M.mem x A → M.app r x = M.app g (M.app f x) := by
  obtain ⟨r,rr⟩ := M.relate A C (push f (M.env g))
    (fun s => ∃ u, M.atPair (s 2) (s 0) u ∧ M.atPair (s 3) u (s 1)) (by sets16410)
  change M.Rel A C r (fun x y => ∃ u, M.atPair f x u ∧ M.atPair g u y) at rr
  obtain ⟨r',rm,read⟩ := select rr (fun x hx =>
    ⟨_,(gm.2 _ (fm.2 _ hx).1).1,_,(fm.2 _ hx).2,(gm.2 _ (fm.2 _ hx).1).2⟩)
  refine ⟨r',rm,fun x hx => ?_⟩
  obtain ⟨u,p,q⟩ := read x hx
  exact (map_at gm q).symm.trans (congrArg (M.app g) (map_at fm p).symm)

theorem omitted_bipartite_at_fixed_continuum {P R : M.obj}
    (hc : M.Equinum (M.power M.omega) M.K) (small : M.AtMost P M.K) :
    ∃ E, M.Rel M.omegaTwo M.omegaTwo E (M.atPair E) ∧
      OmittedBipartite P R M.omegaTwo M.omegaTwo E := by
  obtain ⟨IJ,ij⟩ := M.cartesian M.omegaTwo M.omegaTwo
  obtain ⟨W,iw⟩ := M.cartesian M.omegaTwo M.omega
  have omegaΘ := M.laws.omegaTwo_spec.1.1.1 _ M.laws.omegaTwo_spec.2.1 _
    M.laws.omegaOne_spec.2.1
  have wSmall : M.AtMost W M.omegaTwo :=
    ZFCModel.trans (product_bound iw ij (M.refl_bound _)
      (sub_bound (M.laws.omegaTwo_spec.1.1.1 _ omegaΘ)))
      (square ⟨M.laws.omegaTwo_spec.1,.inr omegaΘ⟩ ij)
  obtain ⟨r,hr⟩ := M.relate M.omegaTwo W (M.env M.empty)
    (fun s => s 1 = M.ordered (s 0) (s 2)) (by sets16410)
  have thetaSmall : M.AtMost M.omegaTwo W :=
    disjoint_codes hr (fun i hi => ⟨_,(iw _).mpr ⟨i,_,hi,M.laws.infinity.1.1,rfl⟩,rfl⟩)
      (fun x y z _ _ _ e p => (ordered_inj (e.symm.trans p)).1)
  have notUni : ¬BinaryUniversal (M := M) P R W M.omegaTwo := by
    intro h
    obtain ⟨L,LP,F,l,lp,decoder⟩ := binary_universal_yields_tables hc small ij iw h
    exact no_fixed_table_decoder ij lp l small decoder
  obtain ⟨E,notE⟩ : ∃ E, OmittedBipartite P R W M.omegaTwo E := by
    apply Classical.byContradiction
    intro fail
    apply notUni
    intro E
    apply Classical.byContradiction
    intro no
    exact fail ⟨E,no⟩
  obtain ⟨a,am,ai,ao⟩ := antisymm thetaSmall wSmall
  obtain ⟨b,bm,_,_,bInv⟩ := inverse am ai ao
  obtain ⟨E',hE'⟩ := M.relate M.omegaTwo M.omegaTwo (push a (M.env E))
    (fun s => ∃ u, M.atPair (s 2) (s 0) u ∧ M.atPair (s 3) u (s 1)) (by sets16410)
  change M.Rel M.omegaTwo M.omegaTwo E' (fun x y => ∃ u, M.atPair a x u ∧ M.atPair E u y) at hE'
  have eRead (x y) (hx : M.mem x M.omegaTwo) (hy : M.mem y M.omegaTwo) :
      M.atPair E' x y ↔ M.atPair E (M.app a x) y :=
    (hE'.2 _ _ hx hy).trans ⟨fun ⟨u,p,q⟩ => (map_at am p).symm ▸ q,
      fun h => ⟨_,(am.2 _ hx).2,h⟩⟩
  refine ⟨E',⟨hE'.1,fun _ _ _ _ => Iff.rfl⟩,?_⟩
  rintro ⟨f,g,fm,gm,read⟩
  obtain ⟨F,Fm,Fread⟩ := map_composition bm fm
  refine notE ⟨F,g,Fm,gm,fun x y hx hy => ?_⟩
  have inv : M.app a (M.app b x) = x := by
    obtain ⟨z,hz,e⟩ := ao _ hx
    rw [← e,bInv _ hz]
  have bx := (bm.2 _ hx).1
  rw [Fread x hx,← read _ y bx hy,eRead _ _ bx hy,inv]

theorem fixed_continuum_pool_omission (A : HostList M)
    (hc : M.Equinum (M.power M.omega) M.K) (hA : SmallList A M.K) :
    ∃ P R E, Pool A P R ∧ M.AtMost P M.K ∧
      M.Rel M.omegaTwo M.omegaTwo E (M.atPair E) ∧ OmittedBipartite P R M.omegaTwo M.omegaTwo E := by
  obtain ⟨P,R,pool,small⟩ := bounded_pool_exists A M.laws.K_spec.1 hA
  obtain ⟨E,edge,om⟩ := omitted_bipartite_at_fixed_continuum (R := R) hc small
  exact ⟨P,R,E,pool,small,edge,om⟩

end IU16410.CentralPool

#print axioms IU16410.CentralPool.omitted_bipartite_at_fixed_continuum
#print axioms IU16410.CentralPool.fixed_continuum_pool_omission
