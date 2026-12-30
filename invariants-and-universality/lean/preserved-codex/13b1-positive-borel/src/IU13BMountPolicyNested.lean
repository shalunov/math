import IU13BMountPolicyOld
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

theorem later_entry (tm : M.Map T M.omega Y)
    (step : ∀ j, M.mem j M.omega → M.sub (M.app T j) (M.app T (M.succ j))) :
    ∀ n, M.mem n M.omega → ∀ j, M.mem j n → M.sub (M.app T (M.succ j)) (M.app T n) := by
  let A := fun n => ∀ j k s t, M.mem j n → k = M.succ j → M.atPair T k s → M.atPair T n t → M.sub s t
  have all : ∀ n, M.mem n M.omega → A n := by
    refine M.induct (M.env T)
      (fun q => ∀ j k s t, M.mem j (q 0) → k = M.succ j → M.atPair (q 1) k s →
        M.atPair (q 1) (q 0) t → M.sub s t) (by sets16410) ?_ ?_
    · exact fun j _ _ _ je => (M.laws.empty_spec j je).elim
    intro n nw ih
    change A n at ih
    change A (M.succ n)
    rintro j k s t jn rfl js nt
    rw [←map_at tm nt]
    rcases (M.mem_succ _ _).mp jn with lt|rfl
    · exact fun _ h => step _ nw _ (ih _ _ _ _ lt rfl js (tm.2 _ nw).2 _ h)
    rw [←map_at tm js]
    exact fun _ h => h
  intro n nw j jn
  have sw := M.laws.infinity.1.2 _ (M.omega_ord.1 _ nw _ jn)
  exact all _ nw _ _ _ _ jn rfl (tm.2 _ sw).2 (tm.2 _ nw).2

end Policies
end Arena
end IU13B1.Neeman
