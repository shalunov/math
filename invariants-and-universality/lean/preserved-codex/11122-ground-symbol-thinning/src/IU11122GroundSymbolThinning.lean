import IU11122AgreedSymbols

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b μ S β g f p P T L F n E H K Z : V.obj}
variable {k z J W A π Q B ρ N O d α I R Y G M : V.obj}

/-- The set has no measurable null superset for this particular
ground-model probability graph. The set itself can be nonmeasurable. -/
def NoNullHull (V : ZFCModel.{0}) (b μ E : V.obj) :=
  ¬ ∃ U, V.mem U b ∧ V.app μ U = V.empty ∧ V.sub E U

/-- Adjoin the removed patch to a proposed null hull of the difference.
The union and its zero mass come from the original sigma algebra and
the disjoint finite-additivity argument of null_patch_step. -/
theorem lift_ground_hull {E' U : V.obj} (pr : Probability V.toSets X b μ)
    (mh : V.mem H b) (zh : V.app μ H = V.empty) (dif : Diff V.toSets E H E')
    (mu : V.mem U b) (zu : V.app μ U = V.empty) (sub : V.sub E' U) :
    ∃ T, V.mem T b ∧ UnionOf V.toSets U H T ∧ V.app μ T = V.empty ∧ V.sub E T := by
  obtain ⟨T,mt,un⟩ := prefix_event_pair pr.1 mu mh
  refine ⟨T,mt,un,null_patch_step pr mu mh mt un zu zh,?_⟩
  intro x ex
  apply (un x).mpr
  by_cases hit : V.mem x H
  · exact .inr hit
  exact .inl (sub _ ((dif x).mpr ⟨ex,hit⟩))

theorem no_hull_after_patch {E' : V.obj} (pr : Probability V.toSets X b μ)
    (mh : V.mem H b) (zh : V.app μ H = V.empty) (dif : Diff V.toSets E H E')
    (no : NoNullHull V b μ E) : NoNullHull V b μ E' := by
  rintro ⟨U,mu,zu,sub⟩
  obtain ⟨T,mt,_,zt,cover⟩ := lift_ground_hull pr mh zh dif mu zu sub
  exact no ⟨T,mt,zt,cover⟩

/-- Ground thinning with a supplied measurable g agreeing with the
actual chart map K on E. The symbols are the original entries of N.
All indices and all null hulls belong to the same model. -/
theorem ground_symbol_thinning
    (sc : SymbolChart V k S z X J W A π Q B ρ N O K d α β I R)
    (rd : PairReader V S π ρ Y G M) (pr : Probability V.toSets X b μ)
    (mg : Meas V.toSets X b S β g) (sub : V.sub E X)
    (eq : ∀ x, V.mem x E → V.app g x = V.app K x)
    (zs : V.sub Z S) (null : UniversallyNullOn V S β Z)
    (symbols : ∀ x, V.mem x X → ∀ n, V.mem n V.omega → V.mem (V.app (V.app N x) n) Z) :
    ∃ L F H C E', AgreedSymbols V X b S β Q π ρ R Y M N K g E L F ∧
      V.mem H b ∧ V.app μ H = V.empty ∧ Diff V.toSets E H E' ∧ V.sub E' E ∧
      V.sub C Z ∧ V.AtMost C V.omega ∧ V.mem C β ∧
      (∀ x, V.mem x X → ¬ V.mem x H → ∀ n, V.mem n V.omega →
        (V.mem (V.app (V.app F n) x) Z ↔ V.mem (V.app (V.app F n) x) C)) ∧
      (∀ x, V.mem x E' → ∀ n, V.mem n V.omega → V.mem (V.app (V.app N x) n) C) ∧
      (NoNullHull V b μ E → NoNullHull V b μ E') := by
  obtain ⟨L,F,rows⟩ := agreed_symbol_roster sc rd mg sub eq
  obtain ⟨_,_,_,H,C,_,_,_,_,_,_,_,mh,zh,_,cz,small,mc,retain⟩ :=
    coordinate_thinning sc.sym.1 sc.chart.2.2.2.1 zs null pr rows.roster rows.measurable
  obtain ⟨E',dif⟩ := difference V.laws E H
  refine ⟨L,F,H,C,E',rows,mh,zh,dif,fun x mx => ((dif x).mp mx).1,
    cz,small,mc,retain,?_,no_hull_after_patch pr mh zh dif⟩
  intro x mx n mn
  obtain ⟨ex,out⟩ := (dif x).mp mx
  have xx := sub x ex
  have read := retain x xx out n mn
  rw [rows.agrees x ex n mn] at read
  exact read.mp (symbols x xx n mn)

end
end IU11122
