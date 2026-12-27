import QOPerfect
import IU622RecipientDomains
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

open IU16410 IU621
namespace IU622Bind
universe u

open IU823FO IU622F
variable {B : Model.{u}} {mode : IU622.Mode} {L : IU622.Data (native B) mode}
  {P T V W d p : B.obj}

open IU622Join

/-- Every nonempty perfect domain with the original first coordinate fixed. -/
def AllRestrictions (L : IU622.Data (native B) mode) : Prop :=
  ∀ T, IU622F.Perfect B L.C T → ∀ V, IU622.Restriction (native B) L.E L.C L.κ T V →
    ToProduct B L.κ L.C V

theorem product_at {k C : B.obj} (prod : ProductSet B k C W) :
    TaggedBij (native B) V W ↔ ToProduct B k C V := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨W,f,prod,hf⟩
  · rintro ⟨U,f,q,hf⟩
    have e := B.ext U W (fun z => (q z).trans (prod z).symm)
    subst U
    exact ⟨f,hf⟩

namespace Conj
variable (c : Conj L)

theorem all_iff (h : IU621.ZF (native B)) (hp : Product (native B) L.κ (Cantor (native B)) p) :
    AllPerfect (native B) L.κ c.E p ↔ AllRestrictions L := by
  obtain ⟨W,prod⟩ := product_exists B L.κ L.C
  obtain ⟨z,zf,zg,_⟩ := c.e.product h hp prod
  constructor
  · intro all T pt V v
    obtain ⟨sub,eq⟩ := c.inverse_image h pt.1
    have pp := (c.perfect_iff h sub eq).mpr pt
    obtain ⟨A,u⟩ := h.tagged L.κ c.E _
    obtain ⟨d,df,dg,_⟩ := c.restricted h sub eq u v
    exact (product_at prod).mp ((d.tags_iff h z df dg zf zg).mp (all _ pp A u))
  · intro all P pp A u
    have eq := c.image _ pp.1
    have pt := (c.perfect_iff h pp.1 eq).mp pp
    obtain ⟨V,v,_⟩ := L.restrictions (IU622F.zf B) pt.1
    obtain ⟨d,df,dg,_⟩ := c.restricted h pp.1 eq u v
    exact (d.tags_iff h z df dg zf zg).mpr ((product_at prod).mpr (all _ pt V v))

theorem moving_iff (h : IU621.ZF (native B))
    (hd : Tagged (native B) L.κ c.E (Cantor (native B)) d)
    (hp : Product (native B) L.κ (Cantor (native B)) p) :
    (native B).AtMost d p ↔ Moving L := by
  obtain ⟨W,prod⟩ := product_exists B L.κ L.C
  obtain ⟨z,_⟩ := c.e.product h hp prod
  obtain ⟨t,_⟩ := c.totals h hd
  exact (t.change_bound h z).trans ⟨fun v => ⟨W,prod,v⟩,moving_at prod⟩

end Conj

def AnyCondition (L : IU622.Data (native B) mode) : Prop :=
  RowsInject L ∨ AvoidsQuotient L ∨ Recipient.GraphSelector L ∨ AllRestrictions L ∨ Moving L

theorem four_iff_moving [IU611.ZF (native B)] (L : IU622.Data (native B) mode)
    (ad : Formula.holds B.mem (IU611.F.params (native B)) IU611.F.positiveDeterminacy)
    (forward : HCForward (native B)) :
    (RowsInject L ↔ Moving L) ∧ (AvoidsQuotient L ↔ Moving L) ∧
    (Recipient.GraphSelector L ↔ Moving L) ∧ (AllRestrictions L ↔ Moving L) := by
  have h := from611 (native B)
  obtain ⟨c⟩ := conjugacy L
  obtain ⟨q,S,d,p,hq,hs,hd,hp,_⟩ := h.inputs L.κ c.E
  obtain ⟨a,b,t,u,_,_⟩ := qsum_reduction (M := native B) ad hq (c.rows h) hs hd hp forward
  have m := u.trans (c.moving_iff h hd hp)
  exact ⟨(c.classify_iff h).symm.trans m,(a.trans (c.avoids_iff hs hq)).symm.trans m,
    (b.trans (c.selector_iff h hs)).symm.trans m,(t.trans (c.all_iff h hp)).symm.trans m⟩

theorem any_to_moving [IU611.ZF (native B)]
    (ad : Formula.holds B.mem (IU611.F.params (native B)) IU611.F.positiveDeterminacy)
    (forward : HCForward (native B)) (test : AnyCondition L) : Moving L := by
  obtain ⟨a,b,c,d⟩ := four_iff_moving L ad forward
  rcases test with h|h|h|h|h
  · exact a.mp h
  · exact b.mp h
  · exact c.mp h
  · exact d.mp h
  · exact h

end IU622Bind
