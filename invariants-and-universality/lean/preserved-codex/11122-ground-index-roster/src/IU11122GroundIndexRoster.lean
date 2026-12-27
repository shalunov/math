import IU11122CheckedIndices

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b μ S β g E H K Z C I C₀ f h D U E' : V.obj}
variable {k z J W A π Q B ρ N O d α e R Y G M L T P x i n l : V.obj}


/-- The retained domain, patch and symbol set below are exactly the
outputs of ground_symbol_thinning with the supplied g and E. The
original W and A are shared by the chart and the code map. -/
theorem ground_index_roster
    (cm : CodeMap V k X J L T W P A)
    (sc : SymbolChart V k S z X J W A π Q B ρ N O K d α β e R)
    (rd : PairReader V S π ρ Y G M) (pr : Probability V.toSets X b μ)
    (mg : Meas V.toSets X b S β g) (sub : V.sub E X)
    (eq : ∀ x, V.mem x E → V.app g x = V.app K x)
    (zs : V.sub Z S) (null : UniversallyNullOn V S β Z)
    (symbols : ∀ x, V.mem x X → ∀ n, V.mem n V.omega → V.mem (V.app (V.app N x) n) Z) :
    ∃ L' F H C E' I C₀ f h U D, AgreedSymbols V X b S β Q π ρ R Y M N K g E L' F ∧
      V.mem H b ∧ V.app μ H = V.empty ∧ Diff V.toSets E H E' ∧ V.sub E' E ∧
      V.sub C Z ∧ V.AtMost C V.omega ∧ V.mem C β ∧
      (∀ x, V.mem x E' → ∀ n, V.mem n V.omega → V.mem (V.app (V.app N x) n) C) ∧
      (NoNullHull V b μ E → NoNullHull V b μ E') ∧
      IndexRestriction V k z C I C₀ f h ∧ RetainedRosters V k S z W A N E' I C₀ h U D := by
  obtain ⟨L',F,H,C,E',agree,mh,zh,dif,se,cz,small,mc,_,keep,no⟩ :=
    ground_symbol_thinning sc rd pr mg sub eq zs null symbols
  obtain ⟨I,C₀,f,h,res⟩ := restrict_symbol_indices sc.sym small
  obtain ⟨U,D,rows⟩ := retained_rosters cm sc res (fun x mx => sub _ (se x mx)) keep
  exact ⟨L',F,H,C,E',I,C₀,f,h,U,D,agree,mh,zh,dif,se,cz,small,mc,keep,no,res,rows⟩

end
end IU11122
