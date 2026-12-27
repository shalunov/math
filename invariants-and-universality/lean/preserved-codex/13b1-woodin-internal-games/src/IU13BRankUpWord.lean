import IU13BRankUniform
import IU13BWExtension

/-! Prefixes of a branch in the extension. Only finite graphs are
pulled back, using the same word set and the same number assignment.
The branch itself is never required to lie in the ground. -/
namespace IU13B.ModelBT.Wadge.Rank.Height
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Line.Lz
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
variable {F d W x A s u n m β J v : M.obj} {b α : E.obj}

theorem word_length (g : M.Map s m M.omega)
    (q : E.Map (e.j s) (e.j n) E.omega) : m = n := by
  apply M.laws.ext
  intro i
  constructor
  · intro h
    exact (e.mem _ _).mp (pair_domain q ((e.graph _ _ _).mpr (g.2 _ h).2)).1
  · intro h
    have p := (q.2 _ ((e.mem _ _).mpr h)).2
    obtain ⟨z,hz,l⟩ := (e.members s _).mp p
    obtain ⟨j,hj,rfl⟩ := g.1 _ hz
    rw [e.ordered] at l
    exact (e.inj _ _ (ordered_inj (M := E) l).1) ▸ hj

theorem old_prefix (w : words M F) (ww : words E (e.j F))
    (p : followsTree E E.omega (e.j d) (e.j x) b) (h : M.mem n M.omega) :
    ∃ s, M.Map s n M.omega ∧ present M d x s ∧ E.sub (e.j s) b := by
  have hn : E.mem (e.j n) E.omega := by
    rw [← e.natural]
    exact (e.mem _ _).mpr h
  obtain ⟨s,i,q,t,g,u⟩ := p _ hn
  obtain ⟨a,hf,rfl⟩ := (e.members F _).mp ((ww _).mpr ⟨_,hn,q⟩)
  obtain ⟨k,_,m⟩ := (w _).mp hf
  obtain ⟨j,hj,rfl⟩ := (e.members x _).mp u
  exact ⟨a,word_length e m q ▸ m,⟨j,(e.graph _ _ _).mp g,hj⟩,t⟩

theorem prefix_child (p : E.Map b E.omega E.omega) (h : M.mem n M.omega)
    (g : M.Map s n M.omega) (k : M.Map u (M.succ n) M.omega)
    (t : E.sub (e.j s) b) (r : E.sub (e.j u) b) : child M M.omega s u := by
  refine ⟨n,_,h,rfl,g,k,?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := g.1 _ hz
  have y := (k.2 _ ((M.mem_succ _ _).mpr (.inl hi))).2
  have a := map_at p (t _ ((e.graph _ _ _).mpr (g.2 _ hi).2))
  have c := map_at p (r _ ((e.graph _ _ _).mpr y))
  rw [e.inj _ _ (a.symm.trans c)]
  exact y

end IU13B.ModelBT.Wadge.Rank.Height
