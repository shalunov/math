import IU13BMountPolicyRising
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

theorem injective_of_rise (od : M.Ordinal δ) (fm : M.Map f M.omega δ)
    (rise : ∀ i, M.mem i M.omega → M.mem (M.app f i) (M.app f (M.succ i))) :
    M.InjOn f M.omega := by
  let U := fun n => ∀ j x y, M.mem j n → M.atPair f j x → M.atPair f n y → M.mem x y
  have all : ∀ n, M.mem n M.omega → U n := by
    refine M.induct (M.env f)
      (fun s => ∀ j x y, M.mem j (s 0) → M.atPair (s 1) j x → M.atPair (s 1) (s 0) y → M.mem x y)
      (by sets16410) ?_ ?_
    · exact fun _ _ _ j => (M.laws.empty_spec _ j).elim
    intro n nw ih
    change U n at ih
    change U (M.succ n)
    intro j x y jn jx ny
    rw [←map_at fm ny]
    rcases (M.mem_succ _ _).mp jn with earlier|rfl
    · exact od.2.1 _ (fm.2 _ (M.laws.infinity.1.2 _ nw)).1 _ (rise _ nw) _
        (ih _ _ _ earlier jx (fm.2 _ nw).2)
    rw [←map_at fm jx]
    exact rise _ nw
  intro i j iw jw eq
  rcases M.omega_ord.2.2 _ _ iw jw with e|e|e
  · exact e
  · exact (not_self M _ (eq ▸ all _ jw _ _ _ e (fm.2 _ iw).2 (fm.2 _ jw).2)).elim
  exact (not_self M _ (eq ▸ all _ iw _ _ _ e (fm.2 _ jw).2 (fm.2 _ iw).2)).elim

end Policies
end Arena
end IU13B1.Neeman
