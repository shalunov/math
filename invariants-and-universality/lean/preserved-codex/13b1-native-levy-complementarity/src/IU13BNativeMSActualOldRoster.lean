import IU13BNativeMSKBCheck

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem full_rejection_numbered_roster_is_old {F d π i q T : M.obj}
    (words : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (grid : Grid M π) (pair : Pairing M q) :
    ∃ H, M.Map H M.omega M.omega ∧
    ∀ (E : ZFCModel.{0}) (e : Inclusion M E)
      {j : M.obj} {a Q R A B : E.obj}, M.mem j M.omega →
      PassingWords E (e.j F) (e.j π) (e.j i) (e.j q) (e.j T)
        E.omega E.empty a E.empty E.empty Q →
      E.Rel Q Q R (KBLtWord E) →
      NumberCut E Q (e.j d) (e.j j) A → OrderCut E R A B →
      ∃ u Q₀ R₀ A₀ B₀,
        M.sub u (M.app H j) ∧ same E (e.j (M.app H j)) a (e.j u) ∧
        PassingWords M F π i q T M.omega M.empty u M.empty M.empty Q₀ ∧
        M.Rel Q₀ Q₀ R₀ (KBLtWord M) ∧ NumberCut M Q₀ d j A₀ ∧ OrderCut M R₀ A₀ B₀ ∧
        A = e.j A₀ ∧ B = e.j B₀ := by
  obtain ⟨H,hm,locality⟩ := actual_passing_roster_locality (i := i) words dm di grid
  refine ⟨H,hm,?_⟩
  intro E e j a Q R A B jw pq kr nc oc
  have hj := (hm.2 _ jw).1
  obtain ⟨u,hu,sameu⟩ := full_receiving_real_has_old_prefix e hj a
  obtain ⟨Q₀,p₀⟩ := exists_passingWords M F π i q T M.omega M.empty u M.empty M.empty
  obtain ⟨R₀,r₀,_,_,_⟩ := raw_nor_kb_order words p₀
  have qs : M.sub Q₀ F := fun a aq => ((p₀ _).mp aq).1
  obtain ⟨d₀,dr⟩ := M.relate Q₀ M.omega (M.env d)
    (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change M.Rel Q₀ M.omega d₀ (M.atPair d) at dr
  obtain ⟨d₀m,dread⟩ := dr.map (by
    intro a aq
    have v := dm.2 _ (qs _ aq)
    exact ⟨_,v.1,v.2,fun _ _ h => (map_at dm h).symm⟩)
  have d₀i : M.InjOn d₀ Q₀ := fun a b aq bq t => di _ _ (qs _ aq) (qs _ bq)
    ((map_at dm (dread _ aq)).trans (t.trans (map_at dm (dread _ bq)).symm))
  obtain ⟨_,_,S,O,_,_,cut,_,_⟩ := exact_number_cut_orders (R := R₀) d₀m d₀i
  let A₀ := M.app S j
  let B₀ := M.app O j
  have ca : NumberCut M Q₀ d j A₀ := fun a =>
    ((cut _ jw).1 a).trans (and_congr_right (fun aq =>
      exists_congr (fun k => and_congr_right (fun kj =>
        dr.2 _ _ aq (M.omega_ord.1 _ jw _ kj)))))
  have cb : OrderCut M R₀ A₀ B₀ := (cut _ jw).2.1
  have em : M.Map M.empty M.empty M.omega :=
    ⟨fun a ha => (M.laws.empty_spec _ ha).elim,fun _ ha => (M.laws.empty_spec _ ha).elim⟩
  have pold := passingWords_check e grid pair em p₀
  rw [e.natural,e.zero] at pold
  have ed : E.app (e.j H) (e.j j) = e.j (M.app H j) := app_image e hm jw
  have eq := locality E e (e.j q) (e.j T) E.omega E.empty E.empty (e.j j)
    a E.empty (e.j u) E.empty Q (e.j Q₀) R (e.j R₀) A (e.j A₀) B (e.j B₀)
    (e.natural ▸ (e.mem _ _).mpr jw) pq pold kr (kb_relation_is_check e words qs r₀)
    nc (number_cut_is_check e ca) oc (order_cut_is_check e cb)
    (ed.symm ▸ sameu) (fun _ _ => Iff.rfl)
  exact ⟨u,Q₀,R₀,A₀,B₀,hu,sameu,p₀,r₀,ca,cb,eq.1,eq.2⟩

end IU13B1.NativeProjection
