import IU1083GroundTrace

/-! Identify the residual at the unchanged canonical random stage.
The reverse direction uses the same labels and literally the same forcing object. -/
noncomputable section
namespace IU1083.FO
open IU1082 IUActualGroundForcing ZFSet
variable {M : Z}

theorem forcing_ext {P Q : InternalForcing M}
    (hc : P.carrier = Q.carrier) (ho : P.orderCode = Q.orderCode) : P = Q := by
  cases P
  cases Q
  rw [InternalForcing.mk.injEq]
  exact ⟨hc,ho⟩

theorem table_iff_labels (A : Codes M)
    (meet : ∀ a b : Code, a.raw ∈ M → b.raw ∈ M → (a.meet b).raw ∈ M) (L : Z) :
    Price.table M L ↔ RandomRaw.Labels M L := by
  refine ⟨Price.labels A meet,?_⟩
  intro t a ha n z
  rw [Price.carrier_eq A] at ha
  let p : ↥(RandomRaw.carrier M) := ⟨a.raw,ha⟩
  have e : RandomRaw.code p = a := Code.raw_injective (RandomRaw.raw p)
  have l := t p n z
  rw [e] at l
  simp_rw [Price.heavy_iff A meet a (mem_sep.mp ha).1]
  exact l

theorem analysis_of_ctm (H : CTM M) (A : Codes M) (T : TraceFragment M) : Analysis M := by
  let R := H.toRandomFragment
  have meet (a b : Code) (ha : a.raw ∈ M) (hb : b.raw ∈ M) : (a.meet b).raw ∈ M :=
    R.meet_mem ha hb
  have neg (a : Code) (ha : a.raw ∈ M) : a.neg.raw ∈ M := R.base.pair (R.nat_mem 0) ha
  have hc := Price.carrier_eq A
  have ho := Price.relation_eq A meet neg
  refine ⟨A,T,H.symmetry,hc.symm ▸ R.positive,ho.symm ▸ R.order,?_,?_⟩
  · obtain ⟨L,hL,t⟩ := R.labels
    exact ⟨L,hL,(table_iff_labels A meet L).mpr t⟩
  · intro P hp hq
    have e : P = R.forcing := forcing_ext (hp.trans hc) (hq.trans ho)
    subst P
    exact H.forcing

theorem realization_iff :
    Realization ↔ ∀ᶠ (M : Z) in finiteZFC, Countable (↥M) → CTM M := by
  constructor
  · intro h
    filter_upwards [basic,h] with M b r c
    exact Data.ctm ⟨b,c,(r c).1,(r c).2⟩
  · intro h
    filter_upwards [arithmetic,codes,GroundTrace.traces,h] with M a k t r c
    exact ⟨a,analysis_of_ctm (r c) k t⟩

end IU1083.FO
