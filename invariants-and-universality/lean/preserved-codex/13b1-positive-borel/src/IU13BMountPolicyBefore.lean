import IU13BMountPolicyRich
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

theorem bounded_indices (tm : M.Map T M.omega M.omega) :
    ∀ n, M.mem n M.omega → ∃ b, M.mem b M.omega ∧
      ∀ i y, M.mem i n → M.atPair T i y → M.mem y b := by
  let B := fun n b => ∀ i y, M.mem i n → M.atPair T i y → M.mem y b
  refine M.induct (push M.omega (M.env T))
    (fun q => ∃ b, M.mem b (q 1) ∧ ∀ i y, M.mem i (q 0) → M.atPair (q 2) i y → M.mem y b)
    (by sets16410) ?_ ?_
  · exact ⟨_,M.laws.infinity.1.1,fun _ _ ie => (M.laws.empty_spec _ ie).elim⟩
  intro n nw ih
  change ∃ b, M.mem b M.omega ∧ B n b at ih
  change ∃ b, M.mem b M.omega ∧ B (M.succ n) b
  obtain ⟨b,bw,old⟩ := ih
  have vw := (tm.2 _ nw).1
  have bound : ∃ c, M.mem c M.omega ∧ M.sub b c ∧ M.mem (M.app T n) c := by
    rcases M.omega_ord.2.2 _ _ vw bw with e|e|e
    · exact ⟨_,M.laws.infinity.1.2 _ bw,fun _ h => (M.mem_succ _ _).mpr (.inl h),
        (M.mem_succ _ _).mpr (.inr e)⟩
    · exact ⟨b,bw,fun _ h => h,e⟩
    exact ⟨_,M.laws.infinity.1.2 _ vw,fun _ h =>
      (M.mem_succ _ _).mpr (.inl (M.omega_ord.2.1 _ vw _ e _ h)),at_top _ _⟩
  obtain ⟨c,cw,bc,h⟩ := bound
  refine ⟨c,cw,?_⟩
  intro i y ni t
  rcases (M.mem_succ _ _).mp ni with a|rfl
  · exact bc _ (old _ _ a t)
  exact map_at tm t ▸ h

end Policies
end Arena
end IU13B1.Neeman
