import IU13BMountPolicyCodeActualGames
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
set_option maxRecDepth 18000
open IU16410 IU16410.ZFCModel IU13B.ModelBT
open IU13B1.Large IU13B1.Sparse
namespace IU13B1

/-- Geometry of measure extensions, Theorem 13.B.1, geo:t:positiveborel.
The two spaces and both consequences are interpreted in one extension.
The premise and conclusion use the membership-model notion of consistency. -/
theorem positive_borel (h₀ : IU16410.Consistent Premise) :
    IU16410.Consistent IU13B.ModelBT.Conclusion := by
  obtain ⟨V,δ,κ,_,_,_,_,_,G,z,_,_,_,_,_,_,_,_,P,L,T,D,φ,ψ,sys,_,
    X,r,_,_,I,g₀,g,_,_,count,_,below,wd,dk,mk,_,_,_,_,result⟩ := actual_after_reflection h₀
  exact ⟨_,result.resolve_right (no_native_game_obstruction sys _ g below wd dk mk)⟩

end IU13B1
