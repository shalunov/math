import IU13BNativeMSFiniteDiagonal

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def WordConcentrated (M : ZFCModel.{0}) (n H t : M.obj) :=
  ∀ i, M.mem i n → M.mem (M.app t i) H

def WordRamsey (M : ZFCModel.{0}) (k U n μ : M.obj) :=
  ∀ D, M.mem D μ → ∃ H, M.mem H U ∧ ∀ t, M.Map t n k →
    IncreasingWord M n t → WordConcentrated M n H t → M.mem t D

theorem word_ramsey_successor {k U n X μ ν : M.obj}
    (hU : Ultra M k U) (norm : NormalMeasure M k U) (hk : M.Ordinal k)
    (hω : M.mem M.omega k) (nw : M.mem n M.omega)
    (x : ∀ t, M.mem t X ↔ M.Map t (M.succ n) k)
    (scope : PowerScope M n k μ) (step : FiniteSuccSpec M n U μ X ν)
    (ih : WordRamsey M k U n μ) : WordRamsey M k U (M.succ n) ν := by
  intro D dν
  obtain ⟨sd,A,aμ,sec⟩ := (step _).mp dν
  obtain ⟨R,r⟩ := M.relate A U (push D (M.env n))
    (fun q => ∀ b, M.mem b (q 1) → ∃ t, M.mem t (q 2) ∧
      AppendAt M (q 3) (q 0) b t)
    (by unfold AppendAt; sets16410)
  change M.Rel A U R (fun a B => ∀ b, M.mem b B →
    ∃ t, M.mem t D ∧ AppendAt M n a b t) at r
  obtain ⟨F,fm,read⟩ := select r (fun a ha => sec _ ha)
  obtain ⟨H,hH,hom⟩ := ih _ aμ
  obtain ⟨K,hK,diag⟩ := finite_section_diagonal hU norm hk hω nw
    (fun a aA => scope _ _ aμ aA) fm
  obtain ⟨Z,hZ,zh,zk⟩ := hU.inter _ _ hH hK
  refine ⟨Z,hZ,fun t tm ti tz => ?_⟩
  obtain ⟨a,am,ap⟩ := exact_prefix_graph tm
  have equal j (jn : M.mem j n) : M.app t j = M.app a j := map_at tm (ap _ (am.2 _ jn).2)
  have ai : IncreasingWord M n a := by
    intro i j jn ij
    rw [←equal _ (M.omega_ord.2.1 _ nw _ jn _ ij),←equal _ jn]
    exact ti _ _ ((M.mem_succ _ _).mpr (.inl jn)) ij
  have aH : WordConcentrated M n H a := fun j jn =>
    zh _ (equal _ jn ▸ tz _ ((M.mem_succ _ _).mpr (.inl jn)))
  have aA := hom _ am ai aH
  have n' : M.mem n (M.succ n) := (M.mem_succ _ _).mpr (.inr rfl)
  have bK := zk _ (tz _ n')
  have ab j (jn : M.mem j n) : M.mem (M.app a j) (M.app t n) :=
    equal _ jn ▸ ti _ _ n' jn
  obtain ⟨t',t'D,at'⟩ := read _ aA _ (diag _ _ aA bK ab)
  have eq := appendAt_unique tm ((x _).mp (sd _ t'D)) am ⟨ap,(tm.2 _ n').2⟩ at'
  exact eq.symm ▸ t'D

def DefWordRamsey (M : ZFCModel.{0}) (k U n μ : M.obj) :=
  ∀ D, M.mem D μ → ∃ H, M.mem H U ∧ ∀ t, SupportMap M t n k →
    (∀ i j a b, M.mem j n → M.mem i j → M.atPair t i a → M.atPair t j b → M.mem a b) →
    (∀ i a, M.mem i n → M.atPair t i a → M.mem a H) → M.mem t D

theorem def_word_ramsey_iff {k U n μ : M.obj} (nw : M.mem n M.omega) :
    DefWordRamsey M k U n μ ↔ WordRamsey M k U n μ := by
  constructor
  · intro h D hd
    obtain ⟨H,hH,p⟩ := h _ hd
    refine ⟨H,hH,fun t tm ti th => p _ (supportMap_iff.mpr tm) ?_ ?_⟩
    · intro i j a b jn ij ta tb
      rw [←map_at tm ta,←map_at tm tb]
      exact ti _ _ jn ij
    · exact fun i a ni ta => map_at tm ta ▸ th _ ni
  · intro h D hd
    obtain ⟨H,hH,p⟩ := h _ hd
    refine ⟨H,hH,fun t tm ti th => p _ (supportMap_iff.mp tm) ?_ ?_⟩
    · exact fun i j jn ij => ti _ _ _ _ jn ij
        ((supportMap_iff.mp tm).2 _ (M.omega_ord.2.1 _ nw _ jn _ ij)).2
        ((supportMap_iff.mp tm).2 _ jn).2
    · exact fun i ni => th _ _ ni ((supportMap_iff.mp tm).2 _ ni).2

theorem finite_measure_ramsey {k U A J : M.obj}
    (hU : Ultra M k U) (norm : NormalMeasure M k U) (hk : M.Ordinal k)
    (hω : M.mem M.omega k) (mJ : M.Map J M.omega A)
    (base : M.app J M.empty = M.singleton (M.singleton M.empty))
    (step : ∀ n, M.mem n M.omega → ∃ X, (∀ t, M.mem t X ↔ M.Map t (M.succ n) k) ∧
      FiniteSuccSpec M n U (M.app J n) X (M.app J (M.succ n)))
    (loc : ∀ n, M.mem n M.omega → PowerScope M n k (M.app J n)) :
    ∀ n, M.mem n M.omega → WordRamsey M k U n (M.app J n) := by
  have ind : ∀ n, M.mem n M.omega → ∀ μ, M.atPair J n μ → DefWordRamsey M k U n μ := by
    refine M.induct (push J (push k (M.env U))) (fun s => ∀ μ, M.atPair (s 1) (s 0) μ →
      DefWordRamsey M (s 2) (s 3) (s 0) μ) (by unfold DefWordRamsey SupportMap; sets16410) ?_ ?_
    · intro μ jm
      change M.atPair J M.empty μ at jm
      rw [←map_at mJ jm,base]
      apply (def_word_ramsey_iff M.laws.infinity.1.1).mpr
      intro D hd
      obtain ⟨H,hH⟩ := hU.nonempty
      have e : D = M.singleton M.empty := ((M.laws.pair_spec _ _ _).mp hd).elim id id
      subst D
      refine ⟨H,hH,fun t tm _ _ => (M.laws.pair_spec _ _ _).mpr (.inl ?_)⟩
      apply M.laws.ext
      intro z
      constructor
      · intro hz
        obtain ⟨i,hi,rfl⟩ := tm.1 _ hz
        exact (M.laws.empty_spec _ hi).elim
      · intro hz
        exact (M.laws.empty_spec _ hz).elim
    · intro n nw ih μ hm
      change M.atPair J (M.succ n) μ at hm
      rw [←map_at mJ hm]
      obtain ⟨X,x,sp⟩ := step _ nw
      exact (def_word_ramsey_iff (M.laws.infinity.1.2 _ nw)).mpr
        (word_ramsey_successor hU norm hk hω nw x (loc _ nw) sp
          ((def_word_ramsey_iff nw).mp (ih _ (mJ.2 _ nw).2)))
  exact fun n nw => (def_word_ramsey_iff nw).mp (ind _ nw _ (mJ.2 _ nw).2)

end IU13B1.Large
