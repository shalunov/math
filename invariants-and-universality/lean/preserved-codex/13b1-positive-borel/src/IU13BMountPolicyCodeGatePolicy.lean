import IU13BMountPolicyCodeGateLive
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

variable {e : Equipped a₀ Tree Subtype High Cap}

variable {Worlds νH τ ξ ψ : M.obj}

variable (gate : Gate e νH E)

structure Policy (e : Equipped a₀ Tree Subtype High Cap) (Clock νH : M.obj) where
  accepted : M.obj
  guard : Gate e νH accepted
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
  scheme : Scheme M (OfferedAt e filter accepted) book e.payload a₀.marks M.two Clock
    keys posts inputs append raw typed vertices turns edges reach labels score openDomain first safe safeDomain second
  initial : M.mem (M.ordered M.empty M.empty) book.H
  beginAt : M.mem (M.ordered M.empty (M.ordered M.empty M.empty)) reach

include gate in
theorem Gate.split (wood : Woodin M δ)
    (clk : IU13B1.NativeGstar.GStarBinaryClock M Clock)
    (low : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree) :
    Nonempty (Policy e Clock νH) ∨ ∃ (A : M.obj) (host : Ground M δ W Clock), Choices e A ∧
      host.atoms = OfferedAt e A E ∧ host.payload = e.payload ∧ host.marks = a₀.marks := by
  obtain ⟨a,ca⟩ := e.choices
  let b := e.selected a
  obtain ⟨book,I,Z,O,append,raw,R,P,T,J,G,K,F,A,f,S,B,g,q,hh,_,split⟩ :=
    select_policies (OfferedAt e a E) M.two clk b.pm b.auth
  rcases split with success | safe
  · exact .inl ⟨⟨E,gate,a,ca,book,I,Z,O,append,raw,R,P,T,J,G,K,F,A,f,S,B,g,q,hh,success.2.1⟩⟩
  have two := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  obtain ⟨host,ha,_,hp,hr,_⟩ := q.prepare a₀.inc a₀.stages b.bx b.sub
    (a₀.inc.1.1.1 _ a₀.inc.2.1 _ two) b.dm (gate.starts a wood low empty) safe.1
  exact .inr ⟨a,host,ca,ha,hp,hr⟩


variable {Tree' Subtype' High' Cap' D' T' : M.obj}
include gate in
theorem Gate.select (f : Equipped a₀ Tree' Subtype' High' Cap')
    (wood : Woodin M δ) (dk : M.mem δ κ) (seven : RuleSeven e) (seven' : RuleSeven f)
    (low : M.mem Tree (M.app Tower νL)) (low' : M.mem Tree' (M.app Tower νL))
    (d : Current.Delay M D T Γ Tree) (d' : Current.Delay M D' T' Γ Tree')
    (orig : Current.Dual M δ κ Clock Γ B Tree Tree')
    {𝒢 : Set M.obj} (gen : Generic (levyOrder M δ) 𝒢) :
    Nonempty (Policy e Clock νH) ∨ Nonempty (Policy f Clock νH) := by
  obtain ⟨clk,abc⟩ : IU13B1.NativeGstar.GStarBinaryClock M Clock ∧ Current.Alphabet M κ Γ := by
    obtain ⟨_,_,_,_,_,gnd,_⟩ := orig
    exact ⟨gnd.1,gnd.2.1⟩
  obtain ⟨_,other⟩ := f.gate gate.gap gate.bound
  rcases gate.split wood clk low d.start with win|⟨a,q,c,ha,hp,hr⟩
  · exact .inl win
  rcases other.split wood clk low' d'.start with win|⟨b,r,i,ka,kp,kr⟩
  · exact .inr win
  obtain ⟨F,av,h⟩ := same_extension gen a₀.inc a₀.stages orig q r
  rcases h with l|l
  · exact (gate.excludes ha hp hr wood seven c abc dk d d.start av l).elim
  exact (other.excludes ka kp kr wood seven' i abc dk d' d'.start av l).elim

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
