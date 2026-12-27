import IU611OrdinalExpressions

/-! Every internally derivable formula and every internally finite
list of ordinals can be encoded. No external finiteness hypothesis is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

theorem Expressible.single (hx : Expressible M x) : Expressible M (M.singleton x) := by
  apply hx.add (expressOrd (emptyOrdinal M))
  intro i
  rw [IU611.single]
  exact ⟨Or.inr,fun p => p.resolve_left (z.empty_spec _)⟩

theorem Expressible.pair (hx : Expressible M x) (hy : Expressible M y) :
    Expressible M (M.pair x y) :=
  hy.add hx.single (fun i => by rw [z.pair_spec,IU611.single])

theorem Expressible.ordered (hx : Expressible M x) (hy : Expressible M y) :
    Expressible M (M.ordered x y) := hx.single.pair (hx.pair hy)

theorem Node.express (h : Node M p a i j) (o : M.Ordinal a)
    (hi : Expressible M i) (hj : Expressible M j) : Expressible M p := by
  obtain ⟨_,rfl,rfl⟩ := h
  exact (expressOrd o).ordered (hi.ordered hj)

theorem Derives.express (h : Derives M a b p v) : Expressible M p := by
  have d : DefRel M (fun t _ => Expressible M t) := by
    apply D.binary;apply D.expressible;fo
  apply h.induction d
  intro t i y k ih
  have o := emptyOrdinal M
  have o₁ := succOrdinal o
  have o₂ := succOrdinal o₁
  rcases k with q|⟨_,_,_,_,l,m,g,_⟩|⟨_,_,l,g,_⟩
  · rcases q with ⟨rfl,_⟩|⟨_,_,u,w,⟨n,_⟩|⟨n,_⟩⟩
    · exact expressOrd o
    · exact n.express o (expressOrd (natOrdinal u)) (expressOrd (natOrdinal w))
    exact n.express o₁ (expressOrd (natOrdinal u)) (expressOrd (natOrdinal w))
  · exact g.express o₂ (ih _ _ l) (ih _ _ m)
  exact g.express (succOrdinal o₂) (ih _ _ l) (ih _ _ l)

def OrdList (M : Sets.{u}) (n f : M.obj) :=
  GraphOn M f n ∧ ∀ i x, M.atPair f i x → M.Ordinal x

theorem D.ordList {n f : α → M.obj} (hn : E.V n) (hf : E.V f) :
    D E (fun u => OrdList M (n u) (f u)) := by unfold OrdList;fo

theorem OrdList.express (h : OrdList M n f) (hn : M.mem n M.omega) :
    Expressible M f := by
  let P := fun i => ∀ g, OrdList M i g → Expressible M g
  have dp : DefPred M P := by
    apply D.unary;unfold P;repeat' first | apply D.ordList | apply D.expressible | foStep
  suffices k : P n from k _ h
  refine induct dp ?_ ?_ n hn
  · intro g m
    have eq : g = M.empty := by
      apply z.ext
      intro x
      refine iff_of_false ?_ (z.empty_spec x)
      intro hx
      obtain ⟨_,k,_⟩ := m.1.1 x hx
      exact z.empty_spec _ k
    rw [eq]
    exact expressOrd (emptyOrdinal M)
  intro i hi ih g mg
  have sub : M.sub i (M.succ i) := fun _ hx => succMem.mpr (.inl hx)
  obtain ⟨u,hu,e⟩ := restrictFn mg.1 sub
  have k := ih u ⟨hu,fun j y edge => mg.2 _ _ (e _ edge)⟩
  have last := mg.1.2 i (succMem.mpr (.inr rfl))
  apply ((expressOrd (natOrdinal hi)).ordered (expressOrd (mg.2 _ _ last))).add k
  intro w
  constructor
  · intro hw
    obtain ⟨j,hj,rfl⟩ := mg.1.1 _ hw
    rcases succMem.mp hj with l|rfl
    · left
      rw [←restricted mg.1 hu e l]
      exact hu.2 _ l
    exact .inr rfl
  rintro (q|rfl)
  · exact e _ q
  exact last

end IU611.L
