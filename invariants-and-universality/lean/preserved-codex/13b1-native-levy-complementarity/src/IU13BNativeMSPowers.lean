import IU13BNativeMSState

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem internal_finite_measure_sequence (M : ZFCModel.{0}) (k U : M.obj) :
    ∃ A J, M.Map J M.omega A ∧
    M.app J M.empty = M.singleton (M.singleton M.empty) ∧
    ∀ n, M.mem n M.omega → ∃ X,
      (∀ t, M.mem t X ↔ M.Map t (M.succ n) k) ∧
      FiniteSuccSpec M n U (M.app J n) X (M.app J (M.succ n)) := by
  obtain ⟨P,hP⟩ := M.cartesian M.omega k
  let A := M.power (M.power (M.power P))
  obtain ⟨S,hS⟩ := M.cartesian M.omega A
  let unit := M.singleton (M.singleton M.empty)
  have units (a x : M.obj) : M.mem a (M.singleton x) ↔ a = x :=
    (M.laws.pair_spec _ _ _).trans (iff_of_eq (or_self _))
  have uA : M.mem unit A := by
    apply (M.laws.power_spec _ _).mpr
    intro Y hY
    rw [(units _ _).mp hY]
    apply (M.laws.power_spec _ _).mpr
    intro t ht
    rw [(units _ _).mp ht]
    exact (M.laws.power_spec _ _).mpr (fun _ hz => (M.laws.empty_spec _ hz).elim)
  have zS : M.mem (M.ordered M.empty unit) S :=
    (hS _).mpr ⟨_,_,M.laws.infinity.1.1,uA,rfl⟩
  obtain ⟨F,mF,step⟩ := finite_measure_step_function (U := U) hP hS
  obtain ⟨T,mT,it⟩ := M.iterate mF zS
  have starts : M.app T M.empty = M.ordered M.empty unit := map_at mT it.1
  have exact_index : ∀ n, M.mem n M.omega → ∀ x, M.atPair T n x →
      ∃ μ, x = M.ordered n μ := by
    refine M.induct (M.env T) (fun q => ∀ x, M.atPair (q 1) (q 0) x →
      ∃ μ, x = M.ordered (q 0) μ) (by sets16410) ?_ ?_
    · intro x tx
      exact ⟨unit,(map_at mT tx).symm.trans starts⟩
    · intro n hn ih x tx
      obtain ⟨μ,eq⟩ := ih _ (mT.2 _ hn).2
      obtain ⟨j,j',u,v,X,s,e1,e2,hX,sp⟩ := step _ (mT.2 _ hn).1
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (eq.symm.trans e1)
      have e3 : M.app T (M.succ n) = M.app F (M.app T n) :=
        M.run_eval mF mT it _ hn
      exact ⟨v,((map_at mT tx).symm.trans (e3.trans e2)).trans (congrArg (fun i => M.ordered i v) s)⟩
  obtain ⟨J,r⟩ := M.relate M.omega A (M.env T)
    (fun q => ∃ x, M.atPair (q 2) (q 0) x ∧ x = M.ordered (q 0) (q 1))
    (by sets16410)
  change M.Rel M.omega A J (fun n μ => ∃ x, M.atPair T n x ∧ x = M.ordered n μ) at r
  obtain ⟨mJ,jJ⟩ := r.map (by
    intro n hn
    have tx := (mT.2 _ hn).2
    obtain ⟨μ,e⟩ := exact_index _ hn _ tx
    obtain ⟨i,μ',ni,u,e'⟩ := (hS _).mp (mT.2 _ hn).1
    obtain ⟨_,rfl⟩ := ordered_inj (M := M) (e.symm.trans e')
    refine ⟨μ,u,⟨_,tx,e⟩,?_⟩
    rintro v _ ⟨x,hx,ev⟩
    have q := (map_at mT hx).trans ev
    exact (ordered_inj (M := M) (q.symm.trans e)).2)
  have exact_state n (hn : M.mem n M.omega) : M.app T n = M.ordered n (M.app J n) := by
    obtain ⟨x,tx,e⟩ := jJ _ hn
    exact (map_at mT tx).trans e
  refine ⟨A,J,mJ,?_,?_⟩
  · exact (ordered_inj (M := M) ((exact_state _ M.laws.infinity.1.1).symm.trans starts)).2
  · intro n hn
    obtain ⟨i,j,μ,ν,X,jS,e,e',s,ep⟩ := step _ (mT.2 _ hn).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((exact_state _ hn).symm.trans e)
    subst j
    have rhs := (M.run_eval mF mT it _ hn).trans e'
    obtain ⟨_,rfl⟩ := ordered_inj (M := M) ((exact_state _ (M.laws.infinity.1.2 _ hn)).symm.trans rhs)
    exact ⟨X,fun t => (s t).trans supportMap_iff,ep⟩

end IU13B1.Large
