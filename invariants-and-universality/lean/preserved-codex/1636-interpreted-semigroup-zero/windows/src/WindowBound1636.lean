import WindowDiagram1636

/-! The one-interval contradiction in each quotient of the same product.
This is an internal obstruction to simultaneous diagram realization. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name EastonGround IU1631 IU1632 IU1633 DeltaCount Steps LockedRows
open scoped Classical
variable {g : IU1635.Gates theta nu} {L : Hosts.Ladder} {F : Table g.Full}
    {e : Roster} {W : Name (PosetRO (Pair F e))}
local notation "A" => PosetRO (Pair F e)

theorem missing_pattern (gch : GroundGCH) (hc : g.Closed) (hcc : g.CC)
    (h : Mixed.Calculation L F e W) (U : Ultra A) :
    MissingPattern (obj U (windows L)) := by
  intro B C D ex all
  obtain ⟨b,rfl⟩ := onto U B
  obtain ⟨c,rfl⟩ := onto U C
  obtain ⟨d,rfl⟩ := onto U D
  obtain ⟨p,k⟩ := ((SectionName.raw b).excludes (.raw c) (.raw d)).and
    ((SectionName.raw b).patterns (.raw c) (.raw d) (.raw (windows L)))
  have p0 : ⊥ < p := bot_lt_iff_ne_bot.mpr
    (fun eq => U.bot (U.up eq.le ((k U).mp ⟨ex,all⟩)))
  have hp : Protects g.Full Hosts.V nu := Eq.mp
    (congrArg (fun z => Protects g.Full (Stage z) nu) succ_nu)
    (full_protects_gch isRegular_aleph_one gch hcc)
  refine Hosts.interval_bound (F := F) (e := e) (L := L) (p := p)
    (full_closed isRegular_aleph_one hc) hp h.before.2.2.2.2.1 h.chain h.model.powerNu
    (mk_ord_toType lam).le (diagAt b c d)
    (exclusions fun V hv => ((k V).mpr hv).1) ?_
  intro s
  obtain ⟨q,hq,le,t,a,r⟩ :=
    select_address L b c d p0 (fun V hv => ((k V).mpr hv).2) s
  obtain ⟨z,hz⟩ := readings r
  exact ⟨q,hq,le,t,z,hz⟩
end IU.Model1636.Extension
