import IU13BMountPolicyCodeEntry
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

def SlotsAt (M : ZFCModel.{0}) (q g x : M.obj) :=
  ∃ i, M.mem i q ∧ M.atPair g (M.succ (M.succ i)) x

theorem list_shift (qw : M.mem q M.omega) (gm : M.Map g M.omega U) (fm : M.Map f M.omega U)
    (sh : Shift M g f x) :
    Lists M M.empty q f ↔ SlotsAt M q g x := by
  have iw (i) (iq : M.mem i q) := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ (M.omega_ord.1 _ qw _ iq))
  constructor
  · rintro ⟨i,z,_,_,_,iq,rfl,rfl,rfl,zx,px⟩
    have e := (map_at fm (sh.2 _ (iw i iq))).symm.trans
      ((map_at fm px).trans ((map_at fm zx).symm.trans (map_at fm sh.1)))
    exact ⟨i,iq,e ▸ (gm.2 _ (iw i iq)).2⟩
  rintro ⟨i,iq,h⟩
  exact ⟨i,x,_,_,_,iq,rfl,rfl,rfl,sh.1,map_at gm h ▸ sh.2 _ (iw i iq)⟩

variable (rows : Rule5.Frame.Uniform.Family M Prod Raw Idx Window Free Nm Var Global)
    (vars : Variables M Var Nm Global)
include rows vars

theorem collect_slots (qw : M.mem q M.omega) :
    Uniformly M Raw Idx Window Free Nm
      (fun U g => ∀ x, M.mem x U → (M.mem x (M.app g M.empty) ↔ SlotsAt M q g x))
      (fun j => M.mem j (M.succ (M.succ q))) := by
  have ow := M.laws.infinity.1.2 _ M.laws.infinity.1.1
  have test := many_atom rows (uVariable vars M.laws.infinity.1.1) (uVariable vars ow) false
  have lit := all_lists rows vars qw
  have iff₀ := many_and rows (many_imp rows test lit) (many_imp rows lit test)
  have sw := M.laws.infinity.1.2 _ qw
  have tw := M.laws.infinity.1.2 _ sw
  apply forAll rows iff₀ (fun _ g x => M.mem x (M.app g M.empty) ↔ SlotsAt M q g x)
  · intro U Sat us g gm x xu f fm sh
    change ((M.mem (M.app f M.empty) (M.app f (M.succ M.empty)) → Lists M M.empty q f) ∧
      (Lists M M.empty q f → M.mem (M.app f M.empty) (M.app f (M.succ M.empty)))) ↔ _
    rw [map_at fm sh.1,map_at fm (sh.2 _ M.laws.infinity.1.1),list_shift qw gm fm sh]
    exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
  intro j jw dep
  apply pred_lt tw
  have bound (p : M.succ j = M.empty ∨ M.succ j = M.succ M.empty) :
      M.mem (M.succ j) (triple M q) := by
    rcases p with a | a
    · exact (M.succ_ne _ a).elim
    rw [a]
    exact below_top (succ_lt sw (zero_successor qw))
  exact dep.elim (fun d => d.elim bound id) (fun d => d.elim id bound)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
