import IU1772Display
/-! The ground table of all forced memberships for an arbitrary ground domain. Its filter section recovers the whole intersection with the named set. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)


variable (B : GroundZF M) {A τ : ZFSet.{u}}
include B in
theorem membership_table (ha : A ∈ M) (ht : τ ∈ M) :
    ∃ D ∈ M, D ⊆ prod A P.carrier ∧
      ∀ x ∈ A, ∀ p : P.Conditions,
        pair x p.val ∈ D ↔ AtomicForcesMem P p (checkName P x) τ := by
  have b := B.basic.checkFragment P
  obtain ⟨F,hf,h⟩ := checkGraph P b ha
  have hf' := CheckFormula.correct P b.toGroundBase h.1
  have dom := (CheckFormula.entry P hf' (CheckFormula.canonical P b.toGroundBase h)).2.2
  have f : Defin M (Param M) (fun z =>
      ∃ x ∈ M, ∃ p ∈ M, z = pair x p ∧ ∃ w ∈ M, pair x w ∈ F ∧
      DecisionFormula.Member M P.carrier P.orderCode p w τ) :=
    .ex (.ex (.conj (.pairIs (More.old More.new) More.new (More.old (More.old Param.arg)))
      (.ex (.conj (.edge (More.old (More.old More.new)) More.new
        (More.old (More.old (More.old (Param.const hf)))))
        (.fm (More.old (More.old (More.old (Param.const P.carrier_mem))))
          (More.old (More.old (More.old (Param.const P.order_mem)))) (More.old More.new) More.new
          (More.old (More.old (More.old (Param.const ht)))))))))
  obtain ⟨D,hd,e⟩ := cut P B (b.prod ha P.carrier_mem) f
  refine ⟨D,hd,fun z hz => ((e z).mp hz).1,?_⟩
  intro x hx p
  have hcheck := (CheckFormula.entry P hf' (dom _ hx)).2.1
  rw [e,← DecisionFormula.member_iff P (B.basic.eqFragment P) p hcheck ht]
  constructor
  · rintro ⟨_,y,_,q,_,eq,w,_,he,m⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    rwa [← CheckFormula.value_eq P b.toGroundBase h.1 he]
  · exact fun e => ⟨pair_mem_prod.mpr ⟨hx,p.property⟩,x,P.down ha hx,p.val,
      P.down P.carrier_mem p.property,rfl,_,hcheck,dom x hx,e⟩

include B in
theorem reading {G : Set P.Conditions} (hG : Generic P G) (ha : A ∈ M)
    {F : ZFSet.{u}} (hf : F ∈ extension P G) :
    ∃ D ∈ M, D ⊆ prod A P.carrier ∧
      ∀ x ∈ A, x ∈ F ↔ ∃ p ∈ G, pair x p.val ∈ D := by
  obtain ⟨σ,hσ,_,rfl⟩ := (mem_extension P G _).mp hf
  obtain ⟨D,hd,sub,e⟩ := membership_table P B ha hσ
  refine ⟨D,hd,sub,?_⟩
  intro x hx
  have hcheck := checkName_mem P (B.basic.checkFragment P) (P.down ha hx)
  have t := ground_atomic_mem P B.basic hG hcheck hσ
  rw [val_checkName P G hG.nonempty] at t
  exact t.trans (exists_congr fun p => and_congr_right fun _ => (e _ hx p).symm)

end MixedBV.Ground.Relative
end
