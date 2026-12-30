import IU13BMountReplyRaw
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
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
variable {r₂ : Loom.GStarRound M} {h' s' y' flag : M.obj}

theorem odd_trace (hr : M.atPair p₀.book.Ranked h₀ (packet₀ r₂))
    (saved : M.mem (M.ordered h₀ (packet₀ r₂)) p₀.posts)
    (reach : M.mem (answered M h₀ r₂) p₀.reach)
    (kw : M.mem k M.omega) (odd : r₂.n = M.succ (M.app Clock k)) :
    ∃ x h', M.atPair p₀.first (answered M h₀ r₂) (ready M h') ∧ Trace p₀ h₀ r₂ x h' := by
  have q := p₀.scheme
  obtain ⟨hh,_,date,_⟩ := q.ranked hr
  have eq := date.symm.trans odd
  have owner := q.graph.odd q.clk kw saved (eq ▸ (q.mount.len.2 _ hh).2)
  obtain ⟨m,step,drop⟩ := q.policies.open_answer reach owner
  obtain ⟨x,h',sel,raw⟩ := trace hr step m drop
  have dom := (q.policies.openDomain _).mpr ⟨reach,owner⟩
  exact ⟨x,h',sel ▸ (q.policies.openMap.2 _ dom).2,raw⟩

theorem even_trace (hr : M.atPair p₀.book.Ranked h₀ (packet₀ r₂))
    (saved : M.mem (M.ordered h₀ (packet₀ r₂)) p₀.posts)
    (reach : M.mem (answered M h₀ r₂) p₀.reach)
    (kw : M.mem k M.omega) (even : r₂.n = M.app Clock k) (xb : M.mem x M.two) :
    ∃ h', Trace p₀ h₀ r₂ x h' := by
  have q := p₀.scheme
  obtain ⟨hh,pk,date,_⟩ := q.ranked hr
  have eq := date.symm.trans even
  have other := q.graph.even q.clk kw saved q.mount.len (eq ▸ (q.mount.len.2 _ hh).2)
  have bit : M.mem x e₁.atoms.X := by rw [e₁.bx]; exact xb
  have input := (q.data.pairs _).mpr ⟨_,_,saved,bit,rfl⟩
  obtain ⟨hh',raw⟩ := q.data.action.2 _ input
  have yp := (q.graph.history hh').1
  have step := (q.graph.third saved yp).mpr ⟨x,_,rfl,raw⟩
  obtain ⟨m,drop⟩ := q.policies.open_other reach other yp step
  obtain ⟨y,s,eq',record⟩ := trace hr step m drop
  have entered := q.mount.replace pk bit
  have real := q.data.rawRead _ _ x hh saved bit entered
  have read := (q.data.appendRead _ _ hh entered).2.2
  rw [←real,←date,(ordered_inj (M := M) eq').2] at read
  have xy : y = x := congrArg Loom.GStarRound.x (packet_inj (record.stamp.symm.trans read))
  exact ⟨s,xy ▸ record⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
