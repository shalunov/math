import IU13BMountPolicyCodeSlots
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

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

def Body (M : ZFCModel.{0}) (key q g u : M.obj) :=
  M.atPair (M.app g M.empty) key u ∧
    ∀ x, M.mem x u ↔ ∃ i, M.mem i q ∧ M.atPair g (M.succ i) x

theorem shift_body (qw : M.mem q M.omega) (tr : M.isTrans U)
    (gm : M.Map g M.omega U) (u₀ : M.mem u U) (fm : M.Map f M.omega U) (sh : Shift M g f u) :
    M.atPair (M.app f M.one) key (M.app f M.empty) ∧
      (∀ x, M.mem x U → (M.mem x (M.app f M.empty) ↔ SlotsAt M q f x)) ↔ Body M key q g u := by
  have one : M.app f M.one = M.app g M.empty := map_at fm (sh.2 _ M.laws.infinity.1.1)
  have si i (iq : M.mem i q) := M.laws.infinity.1.2 _ (M.omega_ord.1 _ qw _ iq)
  rw [one,map_at fm sh.1]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro a x
    constructor
    · intro xu
      obtain ⟨i,iq,fi⟩ := (a _ (tr _ u₀ _ xu)).mp xu
      have e := (map_at fm (sh.2 _ (si _ iq))).symm.trans (map_at fm fi)
      exact ⟨i,iq,e ▸ (gm.2 _ (si _ iq)).2⟩
    rintro ⟨i,iq,gi⟩
    exact (a _ (pair_domain gm gi).2).mpr ⟨i,iq,map_at gm gi ▸ sh.2 _ (si _ iq)⟩
  intro a x _
  refine (a _).trans ⟨?_,?_⟩
  · rintro ⟨i,iq,gi⟩
    exact ⟨i,iq,map_at gm gi ▸ sh.2 _ (si _ iq)⟩
  rintro ⟨i,iq,fi⟩
  have e := (map_at fm (sh.2 _ (si _ iq))).symm.trans (map_at fm fi)
  exact ⟨i,iq,e ▸ (gm.2 _ (si _ iq)).2⟩

theorem node_body (tr : M.isTrans U) (gm : M.Map g M.omega U) :
    Current.NodeAt M q s t g ↔ ∃ u, M.mem u U ∧ Body M (M.ordered s t) q g u := by
  constructor
  · rintro ⟨S,u,gs,eq,hit⟩
    exact ⟨u,(Current.fields tr (tr _ (pair_domain gm gs).2 _ hit)).2, by rw [map_at gm gs]; exact hit,eq⟩
  rintro ⟨u,_,hit,eq⟩
  exact ⟨_,u,(gm.2 _ M.laws.infinity.1.1).2,eq,hit⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
