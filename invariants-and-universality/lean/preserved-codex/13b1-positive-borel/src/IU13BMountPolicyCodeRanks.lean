import IU13BMountPolicyCodeRead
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

variable {β₀ S₀ : M.obj}
theorem all_ranks
    (inc : Inaccessible M δ) (lev : levels M δ W)
    (o : M.Ordinal θ) (tower : levels M θ Tower)
    (bt : M.mem (M.succ β₀) (M.succ θ)) (db : M.mem δ β₀)
    (sy : Rule5.Frame.Syntax M Prod Raw) (rawFree : RawFree M Raw Var F)
    (finite : FiniteNames M EncName Pool Names) (pool : M.sub (M.app W δ) Pool)
    (book : AddressBook M EncName Var namedδ)
    (gl : ∀ j x, M.atPair Global j x ↔ j = namedδ ∧ x = δ)
    (prod : M.Product Raw Names Codes)
    (lift : ∀ c m, M.mem c Raw → M.mem m Names → ∀ i,
      M.atPair Free (M.ordered c m) i ↔ M.mem i M.omega ∧ M.atPair F c i)
    (dec : RawDecoders M Raw EL ER ML MR Mk Fl Fr Bdy)
    (anchor : M.atPair Sats (M.succ β₀) S₀)
    (frozen : ∀ β S, M.mem (M.succ β) (M.succ θ) → M.mem δ β → M.atPair Sats (M.succ β) S →
      FrozenGlobal M (M.app Tower (M.succ β)) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S) :
    ∃ Window Requests Marks,
      (∀ U Sat, M.atPair Window U Sat ↔ ∃ β, M.mem (M.succ β) (M.succ θ) ∧ M.mem δ β ∧
        M.atPair Sats (M.succ β) Sat ∧ U = M.app Tower (M.succ β)) ∧
      Registry M Raw Free (M.app EncName M.empty) Window Codes Requests Marks := by
  obtain ⟨X,r⟩ := window (δ := δ) tower Sats
  have ps : Parser M δ W Prod Raw F EncName Pool Names Var namedδ Global Par Codes Free
      EL ER ML MR Mk Fl Fr Bdy X := by
    refine ⟨inc,lev,sy,rawFree,finite,pool,book,gl,prod,lift,dec,
      ⟨_,_,(r _ _).mpr ⟨β₀,bt,db,anchor,rfl⟩⟩,?_⟩
    intro U Sat us
    obtain ⟨β,b,d,e,rfl⟩ := (r _ _).mp us
    refine ⟨tower.trans o b,tower.ordinals o b _ (below_top d),?_,frozen _ _ b d e⟩
    rw [←tower.agree lev o (below_top (below_le o b (below_top d))) (at_top _ _)]
    exact tower.mono o b (below_top d)
  obtain ⟨req,m,h⟩ := ps.register
  exact ⟨X,req,m,r,h⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
