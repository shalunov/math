import IU13BNativeMSSelectorSyntax

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem finite_measure_coherent {k U A J : M.obj}
    (hU : Ultra M k U) (mJ : M.Map J M.omega A)
    (base : M.app J M.empty = M.singleton (M.singleton M.empty))
    (step : ∀ n, M.mem n M.omega → ∃ X,
      (∀ t, M.mem t X ↔ M.Map t (M.succ n) k) ∧
      FiniteSuccSpec M n U (M.app J n) X (M.app J (M.succ n)))
    (loc : ∀ n, M.mem n M.omega → PowerScope M n k (M.app J n) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t n k) ∧ PowerFilter M X (M.app J n)) :
    ∀ n, M.mem n M.omega → CoherentAt M M.omega k J n := by
  refine M.induct (push M.omega (push k (M.env J)))
    (fun q => CoherentAt M (q 1) (q 2) (q 3) (q 0))
    (by unfold CoherentAt SupportStock SupportMap DefIncSelector DefWordRead MeasuresBy; sets16410) ?_ ?_
  · intro m f X Y p μ η _ fS _ hX hY pS _ jμ jη
    change M.atPair J M.empty μ at jμ
    have fm := supportMap_iff.mp fS
    have pM := supportMap_iff.mp pS
    have em : m = M.empty := M.laws.ext _ _ (fun a =>
      ⟨fun ha => (M.laws.empty_spec _ (fm.2 _ ha).1).elim,
        fun ha => (M.laws.empty_spec _ ha).elim⟩)
    subst m
    have dμ := (map_at mJ jμ).symm.trans base
    have dη := (map_at mJ jη).symm.trans base
    rw [dμ,dη]
    have si (p q : M.obj) : M.mem p (M.singleton q) ↔ p = q :=
      (M.laws.pair_spec _ _ _).trans (iff_of_eq (or_self _))
    have empty_maps t : M.Map t M.empty k ↔ t = M.empty := by
      constructor
      · intro tm
        apply M.laws.ext
        intro z
        constructor
        · intro zt
          obtain ⟨i,hi,_,_,_⟩ := tm.1 _ zt
          exact (M.laws.empty_spec _ hi).elim
        · intro h
          exact (M.laws.empty_spec _ h).elim
      · rintro rfl
        exact ⟨fun _ h => (M.laws.empty_spec _ h).elim,fun _ h => (M.laws.empty_spec _ h).elim⟩
    have x0 a : M.mem a X ↔ a = M.empty := (hX a).trans (supportMap_iff.trans (empty_maps _))
    have y0 a : M.mem a Y ↔ a = M.empty := (hY a).trans (supportMap_iff.trans (empty_maps _))
    intro D C dY ce
    rw [si,si]
    refine ⟨fun eq => ?_,fun eq => ?_⟩
    · have dd : M.mem M.empty D := by
        obtain ⟨_,b,pb,db⟩ := (ce M.empty).mp (eq.symm ▸ (si _ _).mpr rfl)
        have eq := (y0 b).mp ((pair_domain pM pb).2)
        exact eq ▸ db
      exact M.laws.ext _ _ (fun a =>
        ⟨fun ha => (si _ _).mpr ((y0 a).mp (dY _ ha)),fun ha => ((si _ _).mp ha).symm ▸ dd⟩)
    · have ex := (x0 M.empty).mpr rfl
      have py := pM.2 _ ex
      have ec := (y0 _).mp py.1
      have dd : M.mem M.empty C := (ce _).mpr
        ⟨ex,_,ec ▸ py.2,eq.symm ▸ (si _ _).mpr rfl⟩
      exact M.laws.ext _ _ (fun a =>
        ⟨fun ha => (si _ _).mpr ((x0 a).mp ((ce a).mp ha).1),fun ha => ((si _ _).mp ha).symm ▸ dd⟩)
  · intro n hn C m f X' Y' q μ' η' mw fs inc xs ys qs read jμ jη
    change CoherentAt M M.omega k J n at C
    change M.atPair J (M.succ n) μ' at jμ
    rw [←map_at mJ jμ,←map_at mJ jη]
    have nn := M.laws.infinity.1.2 _ hn
    have fm := supportMap_iff.mp fs
    have qm := supportMap_iff.mp qs
    have inc' := (def_inc_selector_iff mw fm).mp inc
    have x' t := (xs t).trans supportMap_iff
    have y' t := (ys t).trans supportMap_iff
    have qr t (tx : M.mem t X') : WordReindex M m f t (M.app q t) :=
      (def_word_read_iff fm ((x' _).mp tx) ((y' _).mp (qm.2 _ tx).1)).mp (read _ _ tx (qm.2 _ tx).2)
    obtain ⟨X,x,Fμ⟩ := (loc _ hn).2
    obtain ⟨Z,z,stμ⟩ := step _ hn
    have xz : Z = X' := M.laws.ext _ _ (fun a => (z a).trans ((x' a).symm))
    subst Z
    rcases selector_last_cases mw hn fm inc' with low|⟨i,iw,rfl,last,g,gm,gi,same⟩
    · obtain ⟨P,pm,pr⟩ := word_reindex_relation low x y'
      exact selector_omits_last_join hU low x x' y' pm qm pr qr Fμ (loc _ hn).1 stμ
        (coherent_at_consumer C mJ hn mw low inc' x y' pm pr)
    · obtain ⟨Y,y,Fη⟩ := (loc _ iw).2
      obtain ⟨Z,z,stη⟩ := step _ iw
      have zy : Z = Y' := M.laws.ext _ _ (fun a => (z a).trans ((y' a).symm))
      subst Z
      obtain ⟨P,pm,pr⟩ := word_reindex_relation gm x y
      exact selector_keeps_last_join hU gm last same x y x' y' pm qm pr qr Fμ Fη
        (loc _ hn).1 (loc _ iw).1 stμ stη (coherent_at_consumer C mJ hn iw gm gi x y pm pr)

end IU13B1.Large
