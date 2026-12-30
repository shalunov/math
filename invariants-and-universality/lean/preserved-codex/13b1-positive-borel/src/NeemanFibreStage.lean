import NeemanFiber
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {κ Λ K F X B θ H : M.obj}

/-- Quantifiers on the sequence, its type and the two fibres are
restricted to the issuing stage. Prefixes themselves are finite rows. -/
def StageComplete (M : ZFCModel.{0}) (X κ Λ K : M.obj) :=
  ∀ C u l, M.mem C X → M.mem u X → M.mem l X → M.Map u M.omega C → M.Map l M.omega Λ →
    (∀ n, M.mem n M.omega → ∃ B, M.atPair K (M.ordered n (M.app u n)) B ∧ PrefixIn M Λ l n B) →
    ∃ v, M.mem v X ∧ M.Map v M.omega κ ∧ ∀ n, M.mem n M.omega → PrefixIn M κ v n (M.app u n)

def HasLists (M : ZFCModel.{0}) (X B : M.obj) :=
  ∀ f, M.Map f M.omega B → M.mem f X

theorem initial_lists (cf : M.Cofinality θ θ) (w : M.mem M.omega θ)
    (h : levels M θ H) (b : M.mem B (M.app H θ)) : HasLists M (M.app H θ) B := by
  intro f m
  have z := initial cf w h
  obtain ⟨U,u⟩ := M.map_space M.omega B
  exact z.trans _ (Lift.rank_tuples cf.1.1 (regular_limit cf w) h z.nat b u) _ ((u _).mpr m)

/-- Only sequences bounded by a transitive container of the table
and sequences of support ordinals are used in this transfer. -/
theorem complete_at_table (cc : StageComplete M X κ Λ K) (bx : M.mem B X)
    (t : M.isTrans B) (k : M.mem K B) (sets : HasLists M X B) (labels : HasLists M X Λ) :
    CountablyComplete M κ Λ K := by
  intro C u l m ml h
  have b : M.Map u M.omega B := by
    refine ⟨m.1,fun n nw => ⟨?_,(m.2 _ nw).2⟩⟩
    obtain ⟨_,e,_⟩ := h _ nw
    have p := key_mem t k e
    have y := t _ p (M.pair n (M.app u n)) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
    exact t _ y _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨v,_,mv,r⟩ := cc B u l bx (sets _ b) (labels _ ml) b ml h
  exact ⟨v,mv,r⟩

theorem initial_fiber (cf : M.Cofinality θ θ) (w : M.mem M.omega θ)
    (h : levels M θ H) (l : M.mem Λ (M.app H θ)) (k : M.mem K (M.app H θ))
    (table : Cylinders M κ Λ F K) (cc : StageComplete M (M.app H θ) κ Λ K) :
    PairFiber M κ Λ F := by
  obtain ⟨B,b,u,t⟩ := rank_bounds cf.1.1 (regular_limit cf w) h _ k
  exact cylinder_fiber table (complete_at_table cc b t u (initial_lists cf w h b)
    (initial_lists cf w h l))

end IU13B1.Neeman
