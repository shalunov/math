import IU13BMountPolicyCodeReadInduction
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

open Rule5.HistoryMark Rule5.Scope
variable {EncName Pool Names namedδ Par Codes FF EL ER ML MR Mk Fl Fr Bdy Sats Tower θ Sat mark : M.obj}

variable {νL : M.obj}

variable {Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par}

variable (e : Equipped a₀ Tree Subtype High Cap)

variable {Worlds νH τ ξ ψ : M.obj}

open Rule5.Scope
variable {PS PR B' D' : M.obj}

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

def TestAt (a₀ : Materials M δ W θ Tower νL Pool Par) (U Low Small t V S : M.obj) :=
  PackedFrame M U Low Small M.omega M.empty M.one M.two (tag M 3) (tag M 4)
    (tag M 5) (tag M 6) (tag M 7) Par a₀.var a₀.main δ a₀.rawStock a₀.enc t V S

theorem test_unique (tr : M.isTrans U) (ru : M.sub a₀.rawStock U)
    (s₁ : TestAt a₀ U Low Small t V S) (s₂ : TestAt a₀ U Low Small t V T)
    (mu : M.mem m U) (mn : CanonicalName M U M.omega Low a₀.enc t V m)
    (cr : M.mem c a₀.rawStock) : Coincide M U Low Small m S T c := by
  obtain ⟨K,km,drop⟩ := frozen_root_rank a₀.sy a₀.dec
  obtain ⟨_,_,_,_,_,lf,rt,bd⟩ := a₀.dec
  refine packed_induction km ?_ cr
  intro a ar ih f fl valid
  obtain ⟨_,_,rfl,s⟩ := s₁ a ar m mu f fl mn valid
  obtain ⟨_,_,rfl,t'⟩ := s₂ a ar m mu f fl mn valid
  rw [s,t']
  refine or_congr Iff.rfl (or_congr ?_ ?_)
  · unfold PackedImp
    refine exists_congr fun b => and_congr_right fun br => exists_congr fun d =>
      and_congr_right fun dr => exists_congr fun x => and_congr_right fun _ =>
      exists_congr fun y => and_congr_right fun _ => and_congr_right fun l =>
      and_congr_right fun r => and_congr_right fun eq => and_congr_right fun eq' => ?_
    subst x y
    have left := (lf.2 _ _ ar br).mpr ((child_at_iff tr (ru _ ar) (ru _ br) _).mp l)
    have right := (rt.2 _ _ ar dr).mpr ((child_at_iff tr (ru _ ar) (ru _ dr) _).mp r)
    exact imp_congr (ih b br (drop _ _ ar br (.inl left)) f fl valid)
      (ih d dr (drop _ _ ar dr (.inr (.inl right))) f fl valid)
  · unfold PackedAll
    refine exists_congr fun d => and_congr_right fun dr => exists_congr fun y =>
      and_congr_right fun _ => and_congr_right fun b => and_congr_right fun eq =>
      forall_congr' fun _ => imp_congr_right fun _ => exists_congr fun g =>
      and_congr_right fun gl => and_congr_right fun gv => and_congr_right fun _ => ?_
    subst y
    have down := (bd.2 _ _ ar dr).mpr ((child_at_iff tr (ru _ ar) (ru _ dr) _).mp b)
    exact ih d dr (drop _ _ ar dr (.inr (.inr down))) g gl gv

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
