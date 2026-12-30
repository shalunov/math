import IU13BMountPolicyCodeBoundBy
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

theorem least_graph (o : M.Ordinal θ) (v : levels M θ Tower) (bt : M.mem β (M.succ θ)) :
    ∃ f, M.Map f (M.app Tower β) β ∧ ∀ a, M.mem a (M.app Tower β) →
      ∀ b, M.mem b a → M.mem (M.app f b) (M.app f a) := by
  obtain ⟨_,tm⟩ := v.1
  have ib i (lt : M.mem i β) := below_top (below_le o bt lt)
  obtain ⟨R,r⟩ := M.relate (M.app Tower β) β (M.env Tower) (fun s =>
    ∃ V, M.atPair (s 2) (s 1) V ∧ M.sub (s 0) V ∧ ∀ j W, M.mem j (s 1) →
      M.atPair (s 2) j W → ¬M.sub (s 0) W) (by int16410)
  change M.Rel (M.app Tower β) β R (fun y i => ∃ V, M.atPair Tower i V ∧ M.sub y V ∧
    ∀ j W, M.mem j i → M.atPair Tower j W → ¬M.sub y W) at r
  obtain ⟨f,fm,rf⟩ := select r (by
    intro y yd
    obtain ⟨C,c⟩ := M.cut β (push Tower (M.env y)) (fun s =>
      ∃ V, M.atPair (s 1) (s 0) V ∧ M.sub (s 2) V) (by int16410)
    change ∀ i, M.mem i C ↔ M.mem i β ∧ ∃ V, M.atPair Tower i V ∧ M.sub y V at c
    obtain ⟨i,lt,sub⟩ := (v.2 _ bt _).mp yd
    obtain ⟨k,kc,minimal⟩ := M.laws.foundation C
      (nonempty_set ((c _).mpr ⟨lt,_,(tm.2 _ (ib _ lt)).2,sub⟩))
    obtain ⟨kb,V,kv,s⟩ := (c _).mp kc
    exact ⟨_,kb,V,kv,s,fun j Z jk jz t => minimal j jk
      ((c _).mpr ⟨(ordinal_le o bt).1 _ kb _ jk,Z,jz,t⟩)⟩)
  refine ⟨f,fm,?_⟩
  intro a ad b ba
  have bd := v.trans o bt _ ad _ ba
  obtain ⟨V,tv,sub,_⟩ := rf _ ad
  rw [← map_at tm tv] at sub
  have fa := (fm.2 _ ad).1
  obtain ⟨j,ja,s⟩ := (v.2 _ (ib _ fa) _).mp (sub _ ba)
  obtain ⟨_,_,_,minB⟩ := rf _ bd
  have bo := ordinal_le o bt
  have jb := bo.1 _ fa _ ja
  rcases bo.2.2 _ _ (fm.2 _ bd).1 jb with h|h|h
  · exact h.symm ▸ ja
  · exact (ord_mem bo fa).1 _ ja _ h
  exact (minB _ _ h (tm.2 _ (ib _ jb)).2 s).elim

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
