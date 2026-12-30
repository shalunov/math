import IU13BMountPolicyCrossing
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

omit q in
def Answers (M : ZFCModel.{0}) (b : GStarAtoms M) (d₀ : Book M) (N typ : M.obj) :=
  ∀ h y, M.mem h N → M.atPair d₀.A h y →
    ∃ r : GStarRound M, M.app typ (M.ordered h y) = M.ordered h (IU13B2.Dyadic.InternalTree.Loom.packet r) ∧
      y = IITriple M r.l r.t r.u ∧ GStarI b r

theorem Scheme.recorded
    (st : Stable M Clock d₀.H N d₀.Length d₀.Moves I Z O₀ raw d₀.A typ act start)
    (ans : Answers M b d₀ N typ)
    (hn : M.mem h N) (move : M.atPair d₀.A h y) (digit : M.mem x b.X) :
    let next := M.app raw (M.ordered (M.app typ (M.ordered h y)) x)
    ∃ r : GStarRound M, y = IITriple M r.l r.t r.u ∧
      GStarI b r ∧ M.app d₀.Prev next = r.u ∧
      M.app (M.app d₀.Subtypes next) (M.app d₀.Length h) = r.w ∧
      M.app (M.app d₀.Words next) (M.app d₀.Length h) = r.t ∧
      M.app (M.app d₀.Lens next) (M.app d₀.Length h) = r.k ∧
      M.sub (M.app d₀.Tape h) (M.app d₀.Tape next) ∧
      M.app (M.app d₀.Tape next) (M.app d₀.Length h) = IU13B2.Dyadic.InternalTree.Loom.packet (withRaw r x) := by
  intro next
  obtain ⟨r,c,e,t⟩ := ans _ _ hn move
  obtain ⟨hh,_,hi⟩ := q.key move
  have zp := (st.posts.2 _ hi).1
  rw [c] at zp
  obtain ⟨_,_,_,pk,eq⟩ := (q.data.posts _).mp zp
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  have p := q.mount.replace pk digit
  have step : next = M.app append (M.ordered h (IU13B2.Dyadic.InternalTree.Loom.packet (withRaw r x))) := by
    unfold next
    rw [c,q.data.rawRead _ _ _ hh zp digit p]
  have hn' : M.mem next d₀.H := step.symm ▸ (q.data.appendMap.2 _
    ((q.data.posts _).mpr ⟨_,_,hh,p,rfl⟩)).1
  obtain ⟨len,sub,top⟩ := q.data.appendRead _ _ hh p
  rw [←step] at len sub top
  obtain ⟨l,w,s,_,prev⟩ := (q.mount.reads _ hn').2.2.2.2.2.2.2 _ (by rw [len];exact at_top _ _)
    (withRaw r x) top
  exact ⟨r,e,t,prev len,s,w,l,sub,top⟩

end Policies
end Arena
end IU13B1.Neeman
