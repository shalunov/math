import IU1772Forcing
/-! Uniform subset names. The reservoir is a set of possible entries, with each original condition replaced by all its strengthenings. -/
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


variable (B : GroundZF M)

def Refines (X x p : ZFSet.{u}) := ∃ r ∈ M, r ∈ P.carrier ∧ pair x r ∈ X ∧ pair p r ∈ P.orderCode

def Pool (X R : ZFSet.{u}) := R ∈ M ∧ X ∈ M ∧ ∀ z, z ∈ R ↔
  ∃ x ∈ M, ∃ p ∈ M, p ∈ P.carrier ∧ z = pair x p ∧ Refines P X x p

include B in
theorem pool {X : ZFSet.{u}} (hX : X ∈ M) : ∃ R, Pool P X R := by
  have base := B.basic.checkFragment P
  have bound := base.prod (base.sUnion (base.sUnion hX)) P.carrier_mem
  have df : Defin M (Param M) (fun z =>
      ∃ x ∈ M, ∃ p ∈ M, p ∈ P.carrier ∧ z = pair x p ∧ Refines P X x p) :=
    .ex (.ex (.conj (.mem More.new (More.old (More.old (Param.const P.carrier_mem))))
      (.conj (.pairIs (More.old More.new) More.new (More.old (More.old Param.arg)))
        (.ex (.conj (.mem More.new (More.old (More.old (More.old (Param.const P.carrier_mem)))))
          (.conj (.edge (More.old (More.old More.new)) More.new (More.old (More.old (More.old (Param.const hX)))))
            (.edge (More.old More.new) More.new (More.old (More.old (More.old (Param.const P.order_mem)))))))))))
  obtain ⟨R,hR,h⟩ := cut P B bound df
  refine ⟨R,hR,hX,fun z => ⟨fun hz => ((h z).mp hz).2,fun hz => (h z).mpr ⟨?_,hz⟩⟩⟩
  obtain ⟨x,_,p,_,hp,rfl,r,_,_,he,_⟩ := hz
  exact pair_mem_prod.mpr ⟨child_bound he,hp⟩

variable {P} {X R U : ZFSet.{u}} {G : Set P.Conditions}

theorem Pool.entry (h : Pool P X R) (x : ZFSet.{u}) (p : P.Conditions) :
    pair x p.val ∈ R ↔ ∃ r : P.Conditions, pair x r.val ∈ X ∧ P.le p r := by
  rw [h.2.2]
  constructor
  · rintro ⟨y,_,q,_,_,e,r,_,hr,hx,hp⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨⟨r,hr⟩,hx,hp⟩
  · rintro ⟨r,hx,hp⟩
    exact ⟨x,P.child_mem h.2.1 hx,
      _,P.down P.carrier_mem p.property,p.property,rfl,_,P.down P.carrier_mem r.property,r.property,hx,hp⟩

theorem Pool.hered (h : Pool P X R) (hn : HereditaryName P X) (sub : U ⊆ R) :
    HereditaryName P U := by
  apply (hereditaryName_iff P _).mpr
  intro z hz
  obtain ⟨x,_,p,_,hp,rfl,r,_,_,e,_⟩ := (h.2.2 z).mp (sub hz)
  exact ⟨x,⟨p,hp⟩,rfl,hereditary_child P hn e⟩

theorem Pool.subset (h : Pool P X R) (hG : Generic P G) (sub : U ⊆ R) :
    val P G U ⊆ val P G X := by
  intro z hz
  obtain ⟨x,p,he,hp,rfl⟩ := (mem_val P G _ _).mp hz
  obtain ⟨r,hx,le⟩ := (h.entry x p).mp (sub he)
  exact (mem_val P G _ _).mpr ⟨x,r,hx,hG.upward hp le,rfl⟩

/- Uniform in G. Only the name of X and the finitely used ground
parameters of the predicate enter the construction. -/
include B in
theorem separate_name (h : Pool P X R) (hn : HereditaryName P X) {w : Nat → ZFSet.{u}}
    (hw : Names P w) (a : Sentence) :
    ∃ U ∈ M, U ⊆ R ∧ HereditaryName P U ∧
      ∀ {G : Set P.Conditions}, Generic P G → ∀ z,
        z ∈ val P G U ↔ z ∈ val P G X ∧
          Holds (extension P G) (push z (fun i => val P G (w i))) a := by
  have df : Defin M (Param M) (fun z =>
      ∃ x ∈ M, ∃ p ∈ M, z = pair x p ∧ Forces M P.carrier P.orderCode p (push x w) a) :=
    .ex (.ex (.conj (.pairIs (More.old More.new) More.new (More.old (More.old Param.arg)))
      (def_force (v := fun b => push b.2.1 w) a (More.old (More.old (Param.const P.carrier_mem)))
        (More.old (More.old (Param.const P.order_mem))) More.new
        (by rintro (_|i); exact More.old More.new; exact More.old (More.old (Param.const (hw i).1))))))
  obtain ⟨U,hU,hu⟩ := cut P B h.1 df
  have sub : U ⊆ R := fun z hz => ((hu z).mp hz).1
  refine ⟨U,hU,sub,h.hered hn sub,?_⟩
  intro G hG z
  have e (x : ZFSet.{u}) : push (val P G x) (fun i => val P G (w i)) =
      (fun i => val P G (push x w i)) := by funext i; cases i <;> rfl
  constructor
  · intro hz
    refine ⟨h.subset hG sub hz,?_⟩
    obtain ⟨x,p,he,hp,rfl⟩ := (mem_val P G _ _).mp hz
    obtain ⟨_,y,_,q,_,eq,ff⟩ := (hu _).mp he
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    rw [e]
    have hx := P.child_mem hU he
    exact (forcing_truth B hG a (hw.more hx (hereditary_child P (h.hered hn sub) he))).mpr
      ⟨p,hp,ff⟩
  · rintro ⟨hz,ha⟩
    obtain ⟨x,r,he,hr,rfl⟩ := (mem_val P G _ _).mp hz
    have hx := P.child_mem h.2.1 he
    have hw' := hw.more hx (hereditary_child P hn he)
    rw [e] at ha
    obtain ⟨q,hq,f⟩ := (forcing_truth B hG a hw').mp ha
    obtain ⟨p,hp,pr,pq⟩ := hG.directed hr hq
    exact (mem_val P G _ _).mpr ⟨x,p,(hu _).mpr ⟨(h.entry x p).mpr ⟨r,he,pr⟩,
      x,hx,_,P.down P.carrier_mem p.property,rfl,force_mono B a hw' pq f⟩,hp,rfl⟩

end MixedBV.Ground.Relative
end
