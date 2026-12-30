import IU13BMountPolicyCodeNoTrace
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

variable {η bank : M.obj}

/-- The actual ground reachability policy stores the original book
and the graph on which it selects its actions. -/
structure Start (e : Equipped a₀ Tree Subtype High Cap) (Clock : M.obj) where
  filter : M.obj
  choices : Choices e filter
  book : Book M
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
  scheme : Scheme M (e.selected filter).atoms book e.payload a₀.marks M.two Clock
    keys posts inputs append raw typed vertices turns edges reach labels score openDomain first safe safeDomain second
  initial : M.mem (M.ordered M.empty M.empty) book.H
  beginAt : M.mem (M.ordered M.empty (M.ordered M.empty M.empty)) reach

theorem Equipped.open_or_stable (wood : Woodin M δ)
    (clk : IU13B1.NativeGstar.GStarBinaryClock M Clock)
    (low : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree) :
    Nonempty (Start e Clock) ∨ ∃ (A : M.obj) (host : Ground M δ W Clock), Choices e A ∧
      host.atoms = (e.selected A).atoms ∧ host.payload = e.payload ∧ host.marks = a₀.marks := by
  obtain ⟨a,ca⟩ := e.choices
  let b := e.selected a
  obtain ⟨book,I,Z,O,append,raw,E,P,T,J,G,K,F,A,f,S,B,g,q,hh,_,split⟩ :=
    select_policies b.atoms M.two clk b.pm b.auth
  rcases split with success | safe
  · exact .inl ⟨⟨a,ca,book,I,Z,O,append,raw,E,P,T,J,G,K,F,A,f,S,B,g,q,hh,success.2.1⟩⟩
  have two := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  obtain ⟨host,ha,_,hp,hr,_⟩ := q.prepare a₀.inc a₀.stages b.bx b.sub
    (a₀.inc.1.1.1 _ a₀.inc.2.1 _ two) b.dm (b.roots wood low empty) safe.1
  exact .inr ⟨a,host,ca,ha,hp,hr⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
