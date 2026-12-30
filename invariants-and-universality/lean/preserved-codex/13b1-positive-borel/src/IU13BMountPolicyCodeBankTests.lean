import IU13BMountPolicyCodeSchedule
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

variable (ps : Parser M δ W Prod Raw F EncName Pool Names Var namedδ Global Par Codes Free
    EL ER ML MR Mk Fl Fr Bdy Window)
include ps

theorem Parser.schedule : ∃ bank, Schedule M δ Raw Free Window Codes bank := by
  obtain ⟨P,prod⟩ := M.cartesian Codes Codes
  obtain ⟨R,r⟩ := schedule_graph M δ Raw Free Window P
  obtain ⟨bank,m,key⟩ := select r (by
    intro q qw
    obtain ⟨p,c,pc,cc,pp,cp,read⟩ := ps.tests qw
    refine ⟨_,(prod _).mpr ⟨p,c,pc,cc,rfl⟩,p,c,rfl,pp,cp,?_⟩
    intro U Sat us g gm x b gx gb
    rw [←map_at gm gx,←map_at gm gb]
    obtain ⟨t,l⟩ := read U Sat us g gm
    refine ⟨t,l.trans ?_⟩
    constructor
    · exact fun ⟨o,k⟩ => ⟨o,_,_,rfl,rfl,k⟩
    rintro ⟨o,_,_,rfl,rfl,k⟩
    exact ⟨o,k⟩)
  refine ⟨bank,?_⟩
  intro q qw
  obtain ⟨p,c,eq,pp,cp,read⟩ := key _ qw
  obtain ⟨p',c',pc,cc,same⟩ := (prod _).mp (m.2 _ qw).1
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (eq.symm.trans same)
  refine ⟨p,c,eq ▸ (m.2 _ qw).2,fun _ e => (map_at m e).symm.trans eq,pc,cc,pp,cp,?_⟩
  intro U Sat us g gm
  obtain ⟨t,l⟩ := read _ _ us _ gm _ _ (gm.2 _ M.laws.infinity.1.1).2 (gm.2 _ qw).2
  refine ⟨t,l.trans ?_⟩
  constructor
  · rintro ⟨o,_,_,rfl,rfl,k⟩
    exact ⟨o,k⟩
  exact fun ⟨o,k⟩ => ⟨o,_,_,rfl,rfl,k⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
