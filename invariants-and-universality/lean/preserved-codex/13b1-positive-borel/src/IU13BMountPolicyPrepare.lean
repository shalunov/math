import IU13BMountPolicyRootTruth
import IU13BMountPolicyGround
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

/-- The selected original relations and policy. All source tables are
retained so statements about a recorded packet refer to this very book. -/
structure Ground (M : ZFCModel.{0}) (δ W Clock : M.obj) where
  atoms : GStarAtoms M
  book : Book M
  payload : M.obj
  marks : M.obj
  rx : M.obj
  keys : M.obj
  posts : M.obj
  inputs : M.obj
  append : M.obj
  raw : M.obj
  typed : M.obj
  vertices : M.obj
  turns : M.obj
  edges : M.obj
  reach : M.obj
  labels : M.obj
  score : M.obj
  openDomain : M.obj
  first : M.obj
  safe : M.obj
  safeDomain : M.obj
  second : M.obj
  scheme : Scheme M atoms book payload marks rx Clock keys posts inputs append raw typed
    vertices turns edges reach labels score openDomain first safe safeDomain second
  binary : atoms.X = M.two
  positions : M.obj
  typ : M.obj
  act : M.obj
  domains : M.obj
  allowed : Starts M book.H book.Moves (M.app W δ) book.A
  domainRead : Measure M atoms book.Moves δ domains
  stable : Stable M Clock book.H positions book.Length book.Moves keys posts inputs raw book.A typ act
    (M.ordered M.empty M.empty)
  answers : Answers M atoms book positions typ
  invariant : ∀ h, M.mem h positions ↔ M.mem h book.H ∧ M.mem (M.ordered M.empty h) safe
variable {K₀ O₀ : M.obj}
variable (q : Scheme M b d₀ Payload Marks rankX Clock I Z O₀ append raw E P T J G K F A f S B g)
include q

theorem Scheme.prepare (inc : Inaccessible M δ) (lev : levels M δ W)
    (bx : b.X = M.two) (sub : M.sub b.types (M.app W δ)) (xd : M.mem rankX δ)
    (dm : M.Map b.domain b.types δ) (rt : Roots M b δ)
    (safe : M.mem (M.ordered M.empty (M.ordered M.empty M.empty)) S) :
    ∃ a : Ground M δ W Clock, a.atoms = b ∧ a.book = d₀ ∧ a.payload = Payload ∧ a.marks = Marks ∧
      a.rx = rankX ∧ a.raw = raw ∧ a.first = f ∧ a.safe = S ∧ a.second = g := by
  have starts := q.available inc lev bx sub xd dm rt
  have start : M.mem (M.ordered M.empty M.empty) d₀.H := (q.mount.histories _).mpr ⟨M.empty,M.empty,M.laws.infinity.1.1,Calculus.empty_map M _,rfl⟩
  obtain ⟨y,_,hy⟩ := starts.choices _ start
  obtain ⟨N,typ,act,st,cut,ans⟩ := q.stable bx safe hy
  obtain ⟨D,d⟩ := q.measure dm
  exact ⟨⟨b,d₀,Payload,Marks,rankX,I,Z,O₀,append,raw,E,P,T,J,G,K,F,A,f,S,B,g,
    q,bx,N,typ,act,D,starts,d,st,ans,cut⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Policies
end Arena
end IU13B1.Neeman
