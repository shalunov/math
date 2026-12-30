import IU13BMountPolicyCodeLeastGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree.Loom (GStarAtoms)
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

theorem BoundBy.complete (o : M.Ordinal θ) (v : levels M θ Tower)
    (ht : M.mem (triple M β) (M.succ θ)) (low : M.mem x (M.app Tower β)) :
    BoundBy M (M.app Tower (triple M β)) x β := by
  have ct := below_top (below_le o ht (at_top _ _))
  have st := below_top (below_le o ct (at_top _ _))
  have bt := below_top (below_le o st (at_top _ _))
  obtain ⟨f,fm,sm⟩ := least_graph o v bt
  have dt : M.mem β (triple M β) := below_top (below_top (at_top M β))
  refine ⟨_,level_mem v ht dt,f,?_,v.trans o bt,low,fm,?_⟩
  · refine (v.2 _ ht _).mpr ⟨_,at_top M (M.succ (M.succ β)),?_⟩
    intro y yf
    obtain ⟨a,ad,rfl⟩ := fm.1 _ yf
    exact ordered_at v st ct (at_top _ _) (at_top _ _) ad (v.ordinals o bt _ (fm.2 _ ad).1)
  intro a ad b ba i _ j _ fa fb
  rw [← map_at fm fa, ← map_at fm fb]
  exact sm a ad b ba

theorem boundBy_code (x b : Nat) :
    codesIn (fun V H r => BoundBy V H (r x) (r b)) := by
  have d := ciBall 1 (ciBall 0 (ciBall (b+4) (ciBall (b+5)
    (ciImp (ciEntry 4 3 1) (ciImp (ciEntry 4 2 0) (ciMem 0 1))))))
  exact changeCode (ciSome (ciSome (ciAnd (ciBall 1 (ciSub 0 2)) (ciAnd (ciMem (x+2) 1)
    (ciAnd (ciMap 0 1 (b+2)) d))))) (fun _ _ _ => Iff.rfl)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
