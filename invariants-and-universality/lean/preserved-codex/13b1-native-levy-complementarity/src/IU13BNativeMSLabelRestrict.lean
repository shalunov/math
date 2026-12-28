import IU13BNativeMSSimultaneousRamsey

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem finite_label_restriction {κ J A Q Q' R R' i i' f f' X X' Y Y' p p' ν ν' : M.obj}
    (iw : M.mem i M.omega) (i'w : M.mem i' M.omega) (mJ : M.Map J M.omega A)
    (coh : CoherentAt M M.omega κ J i')
    (sub : M.sub Q Q') (fm : M.Map f Q i) (fi : M.InjOn f Q) (fo : M.Onto f Q i)
    (fm' : M.Map f' Q' i')
    (ord : ∀ a b, M.mem a Q → M.mem b Q →
      (M.mem (M.app f a) (M.app f b) ↔ M.atPair R a b))
    (ord' : ∀ a b, M.mem a Q' → M.mem b Q' →
      (M.mem (M.app f' a) (M.app f' b) ↔ M.atPair R' a b))
    (edges : ∀ a b, M.mem a Q → M.mem b Q → M.atPair R a b → M.atPair R' a b)
    (hx : ∀ t, M.mem t X ↔ M.Map t i κ) (hx' : ∀ t, M.mem t X' ↔ M.Map t i' κ)
    (hy : ∀ t, M.mem t Y ↔ M.Map t Q κ) (hy' : ∀ t, M.mem t Y' ↔ M.Map t Q' κ)
    (pm : M.Map p X Y) (pm' : M.Map p' X' Y')
    (pr : ∀ t, M.mem t X → WordReindex M Q f t (M.app p t))
    (pr' : ∀ t, M.mem t X' → WordReindex M Q' f' t (M.app p' t))
    (lower : MeasuresBy M X Y (M.app J i) ν p)
    (upper : MeasuresBy M X' Y' (M.app J i') ν' p') :
    ∃ s, M.Map s Y' Y ∧ (∀ t, M.mem t Y' → M.sub (M.app s t) t) ∧
      MeasuresBy M Y' Y ν' ν s := by
  obtain ⟨e,em,inc,er⟩ := finite_sort_inclusion (M.omega_ord.2.1 _ iw) sub fm fi fo fm' ord ord' edges
  obtain ⟨E,Em,Er⟩ := word_reindex_relation em hx' hx
  have vert := coherent_at_consumer coh mJ i'w iw em inc hx' hx Em Er
  obtain ⟨g,gg⟩ := M.relate Q Q' (M.env Q) (fun s => s 0 = s 1) (by sets16410)
  change M.Rel Q Q' g (fun a b => a = b) at gg
  obtain ⟨gm,gr⟩ := gg.map (fun a aq => ⟨a,sub _ aq,rfl,fun _ _ e => e.symm⟩)
  obtain ⟨s,sm,sr⟩ := word_reindex_relation gm hy' hy
  refine ⟨s,sm,fun t ty => ?_,
    label_measure_map_square Em sm pm pm' lower upper vert ?_⟩
  · intro u ut
    have ms := (hy _).mp (sm.2 _ ty).1
    obtain ⟨a,aq,e⟩ := ms.1 _ ut
    rw [e,sr _ ty _ aq,←gr _ aq]
    exact (((hy' _).mp ty).2 _ (sub _ aq)).2
  · intro t tx
    have py := (pm'.2 _ tx).1
    have ex := (Em.2 _ tx).1
    apply model_word_eq_of_eval ((hy _).mp (sm.2 _ py).1) ((hy _).mp (pm.2 _ ex).1)
    intro a aq
    rw [sr _ py _ aq,←gr _ aq,pr' _ tx _ (sub _ aq),pr _ ex _ aq,
      Er _ tx _ (fm.2 _ aq).1,er _ aq]

end IU13B1.Large
