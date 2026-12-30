import IU13BMountPolicyActual
import IU13BMountPolicyRealize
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
variable {K₀ O₀ : M.obj}
variable (q : Scheme M b d₀ Payload Marks rankX Clock I Z O₀ append raw E P T J G K F A f S B g)
include q

theorem Scheme.picked (hs : M.mem (M.ordered M.empty h) S)
    (move : M.atPair d₀.A h a) :
    ∃ r : GStarRound M, r.n = M.app d₀.Length h ∧ r.x = M.empty ∧
      a = IITriple M r.l r.t r.u ∧ M.atPair d₀.Ranked h (IU13B2.Dyadic.InternalTree.Loom.packet r) ∧
      M.mem (M.ordered h (IU13B2.Dyadic.InternalTree.Loom.packet r)) Z ∧
      GStarII b r rankX (M.app d₀.Prev h) (M.app d₀.Lens h)
        (M.app d₀.Words h) (M.app d₀.Subtypes h) (M.app d₀.Inputs h) ∧ GStarI b r ∧
      M.app g (M.ordered M.one (M.ordered h a)) =
        M.ordered M.two (M.ordered h (IU13B2.Dyadic.InternalTree.Loom.packet r)) ∧
      M.mem (M.ordered M.two (M.ordered h (IU13B2.Dyadic.InternalTree.Loom.packet r))) S := by
  obtain ⟨hh,_,k⟩ := q.key move
  obtain ⟨yp,yt⟩ := q.graph.answer k
  have step := (q.graph.first hh yp).mpr ⟨a,rfl,move⟩
  have safe := q.policies.safe_other hs (q.graph.history hh).2 yp step
  obtain ⟨zs,edge⟩ := q.policies.safe_answer safe yt
  obtain ⟨r,en,rx,key,z,_,tag,post,legal,typed⟩ :=
    q.selected hh step edge yp ((q.policies.safe _).mp zs).1
  exact ⟨r,en,rx,(ordered_inj (M := M) (ordered_inj (M := M) key).2).2,
    tag,post,legal,typed,z,z ▸ zs⟩

theorem Scheme.run_digit (zz : M.mem z Z) (xb : M.mem x b.X) :
    M.mem (M.ordered z x) O₀ ∧ M.mem (M.app raw (M.ordered z x)) d₀.H ∧
    M.atPair J (M.ordered M.two z) (M.ordered M.empty (M.app raw (M.ordered z x))) := by
  have px := (q.data.pairs _).mpr ⟨_,_,zz,xb,rfl⟩
  obtain ⟨hh,act⟩ := q.data.action.2 _ px
  exact ⟨px,hh,(q.graph.third zz (q.graph.history hh).1).mpr ⟨_,_,rfl,act⟩⟩

theorem Scheme.safe_digit (zz : M.mem z Z) (zs : M.mem (M.ordered M.two z) S)
    (zt : ¬ M.mem (M.ordered M.two z) T) :
    ∃ x, M.mem x b.X ∧ M.mem (M.ordered M.empty (M.app raw (M.ordered z x))) S ∧
      M.app g (M.ordered M.two z) = M.ordered M.empty (M.app raw (M.ordered z x)) := by
  obtain ⟨hs,edge⟩ := q.policies.safe_answer zs zt
  obtain ⟨x,h,eq,r⟩ := (q.graph.third zz ((q.policies.safe _).mp hs).1).mp edge
  obtain ⟨_,_,_,xb,order⟩ := (q.data.pairs _).mp (pair_domain q.data.action r).1
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) order
  refine ⟨x,xb,?_⟩
  rw [map_at q.data.action r]
  exact ⟨eq ▸ hs,eq⟩

end Policies
end Arena
end IU13B1.Neeman
