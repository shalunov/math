import IU13BMountNearDuoSheetReaderRenew
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}

def React (N : ZFCModel.{0}) (U Zero Bit Types Ar Filter High Cap q arity n l k t u s h Tape Inputs Nxt Raw Edges Reach Score First Hist Len flag want I : N.obj) :=
  ∀ v, N.mem v Types → N.atPair Ar v arity → N.atPair Filter v u → N.atPair High v q → N.atPair Cap v q →
    ∃ x, N.mem x Bit ∧ ∃ y, N.mem y Hist ∧ ∃ Z, N.mem Z U ∧
    Written N U Tape Inputs h y n Nxt Bit x l k t u v s ∧
    Contact N U Zero Bit h n l k t u v s x Raw y Z ∧
    Witness.Progress N U Zero Bit Edges Reach Score First Hist Len Nxt flag want Z x y ∧
    ∃ Y, N.mem Y I ∧ ∃ a, N.mem a I ∧ ∃ i, N.mem i U ∧ ∃ j, N.mem j U ∧
      Y = N.ordered Zero y ∧ a = N.ordered Zero h ∧ Val N Score Y i ∧ Val N Score a j ∧ N.mem i j

theorem react_code (Zero Bit Types Ar Filter High Cap q arity n l k t u s h Tape Inputs Nxt Raw Edges Reach Score First Hist Len flag want I : Nat) :
    Scope.codesIn (fun N U r => React N U (r Zero) (r Bit) (r Types) (r Ar) (r Filter) (r High) (r Cap) (r q) (r arity) (r n) (r l) (r k) (r t) (r u) (r s) (r h) (r Tape) (r Inputs) (r Nxt) (r Raw) (r Edges) (r Reach) (r Score) (r First) (r Hist) (r Len) (r flag) (r want) (r I)) := by
  exact Scope.changeCode (Scope.ciBall Types (Scope.ciImp (Scope.ciEntry (Ar+1) 0 (arity+1))
    (Scope.ciImp (Scope.ciEntry (Filter+1) 0 (u+1))
    (Scope.ciImp (Scope.ciEntry (High+1) 0 (q+1))
    (Scope.ciImp (Scope.ciEntry (Cap+1) 0 (q+1))
    (Scope.ciBex (Bit+1) (Scope.ciBex (Hist+2) (Scope.ciSome (Scope.ciAnd (Written_code (Tape+4) (Inputs+4) (h+4) 1 (n+4) (Nxt+4) (Bit+4) 2 (l+4) (k+4) (t+4) (u+4) 3 (s+4))
    (Scope.ciAnd (Contact_code (Zero+4) (Bit+4) (h+4) (n+4) (l+4) (k+4) (t+4) (u+4) 3 (s+4) 2 (Raw+4) 1 0)
    (Scope.ciAnd (Progress_code (Zero+4) (Bit+4) (Edges+4) (Reach+4) (Score+4) (First+4) (Hist+4) (Len+4) (Nxt+4) (flag+4) (want+4) 0 2 1)
    (Scope.ciBex (I+4) (Scope.ciBex (I+5) (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciOrdered 3 (Zero+8) 5)
    (Scope.ciAnd (Scope.ciOrdered 2 (Zero+8) (h+8))
    (Scope.ciAnd (val_code (Score+8) 3 1)
    (Scope.ciAnd (val_code (Score+8) 2 0)
    (Scope.ciMem 1 0)))))))))))))))))))) (fun _ _ _ => Iff.rfl)


theorem react_source (tr : M.isTrans X) (o : Data p₀ I₀ E₀ X) (pref : Preferred p₀ I₀ E₀)
    (tm : M.mem p₀.book.Tape X) (pm : M.mem p₀.book.Ranked X) (ps : M.mem p₀.posts X)
    (rx : M.mem p₀.reach X) (rm : M.mem p₀.raw X)
    (turn : Turn p₀ h₀ r₁) (act : M.mem (ready M h₀) I₀) (sel : Pick M Clock r₁.n flag want) :
    React M X M.empty M.two e₁.atoms.types e₁.atoms.arity p₀.filter e₁.atoms.high e₁.atoms.cap
      (M.succ r₁.k) (M.succ (M.succ r₁.k)) r₁.n r₁.l r₁.k r₁.t r₁.u r₁.s h₀ p₀.book.Tape p₀.book.Inputs (M.succ r₁.n)
      p₀.raw p₀.edges p₀.reach p₀.score p₀.first p₀.book.H p₀.book.Length flag want I₀ := by
  intro v vt va sub hi cap
  have leg : Loom.GStarI (e₁.selected p₀.filter).atoms (NodeCode.respond r₁ v) :=
    ⟨vt,va,sub,hi,cap⟩
  obtain ⟨b,s,raw,ev,od⟩ := Witness.pick turn leg sel
  have po := post turn leg
  have q := p₀.scheme
  have owns := (q.graph.history turn.hist).2
  have sent := pref.own _ act owns
  obtain ⟨yg,step,_⟩ := q.policies.open_answer turn.active owns
  obtain ⟨i,id,valid⟩ := (q.graph.first turn.hist (q.policies.exactG.1 _ yg)).mp step
  have no := (q.graph.answer (q.key valid).2.2).2
  rw [turn.move] at sent id
  rw [←id] at no
  have now := pref.other _ _ sent no (q.graph.post po.saved) po.step
  have nxt : M.mem (ready M s) I₀ := by
    have len := (q.mount.len.2 _ turn.hist).2
    obtain ⟨k,kw,h|h⟩ := sel
    · have clock := turn.date.symm.trans h.1
      have other := q.graph.even q.clk kw po.saved q.mount.len (clock ▸ len)
      exact pref.other _ _ now other (q.graph.history raw.target).1 raw.edge
    have clock := turn.date.symm.trans h.1
    have own := q.graph.odd q.clk kw po.saved (clock ▸ len)
    have atp := od (fun eq => (tags M).1 (eq.symm.trans h.2.1))
    exact (map_at q.policies.openMap atp) ▸ pref.own _ now own
  have len := (q.mount.len.2 _ raw.target).2
  rw [raw.length] at len
  have rank := q.policies.ranked
  have ranks := rank.2.2.1.map
  have na := val_at ranks raw.reached
  have prev := val_at ranks po.active
  have start := val_at ranks turn.active
  have lower := ord_mem rank.1 (ranks.2 _ turn.active).1
  obtain ⟨a,b',pa,pb,ab⟩ := po.lower
  rw [←map_at ranks pa,←map_at ranks pb] at ab
  exact ⟨b,raw.bit,s,raw.target,_,tr _ rx _ po.active,
    written tr tm o.d17 turn.hist raw,
    ⟨_,(cell tr pm po.record).2,_,tr _ ps _ po.saved,_,(cell tr rm raw.step).1,rfl,rfl,rfl,raw.step,rfl⟩,
    ⟨_,tr _ rx _ raw.reached,_,(cell tr o.d22 na.1).2,_,(cell tr o.d22 prev.1).2,raw.bit,raw.target,
      len,rfl,raw.edge,raw.reached,na.1,prev.1,raw.drop,ev,od⟩,
    _,nxt,_,act,_,(cell tr o.d22 na.1).2,_,(cell tr o.d22 start.1).2,rfl,rfl,na,start,
    lower.1 _ (lower.1 _ turn.decrease _ ab) _ raw.drop⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
