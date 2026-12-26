import IU841Interleave
import IU822Bans
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}


theorem doubleLT (h : d.ZF) {k l i e : M} (a : d.na k k l) (b : d.na i i e) :
    E l e ↔ E k i := by
  have mono : ∀ {k l i e}, d.na k k l → d.na i i e → E k i → E l e := by
    intro k l i e ak bi ki
    exact (memDef _ _).mp (IU822Internal.Bans.double_lt (zf822 h)
      ((add822 h _ _ _).mpr bi) _ _ ((memDef _ _).mpr ki) ((add822 h _ _ _).mpr ak))
  refine ⟨fun lt => ?_,mono a b⟩
  rcases (zf842 h).tri a.1 b.1 with t|rfl|t
  · exact t
  · obtain rfl := addUnique h a b
    exact ((zf842 h).irreflexive _ lt).elim
  · exact ((zf842 h).irreflexive _ (h.transitiveNat _ b.2.2.1 _ lt _ (mono b a t))).elim

theorem noAdjacent (h : d.ZF) {k l i e : M} (a : d.na k k l) (b : d.na i i e)
    (s : sc l e) : False := by
  have pu := IU822Internal.JoinProof.position_unique (zf822 h) ((nat822 h _).mpr b.2.2.1)
  have eq : k = i := pu.unique
    ⟨l,(add822 h _ _ _).mpr a,.inr ((succ822 _ _).mpr s)⟩
    ⟨e,(add822 h _ _ _).mpr b,.inl rfl⟩
  subst i
  obtain rfl := addUnique h a b
  exact (zf842 h).irreflexive _ ((s _).mpr (.inr rfl))

theorem oddLT (h : d.ZF) {k l i e o n : M} (a : d.na k k l) (b : d.na i i e)
    (s : sc l o) (sn : e = n ∨ sc e n) : E o n ↔ E k i := by
  rw [← doubleLT h a b]
  have le : E o n ↔ E o e := by
    rcases sn with rfl | sn
    · rfl
    · exact (sn _).trans (or_iff_left fun eq => noAdjacent h a b (eq ▸ s))
  rw [le]
  exact ⟨fun oe => h.transitiveNat _ b.2.2.1 _ oe _ ((s _).mpr (.inr rfl)),
    fun lt => ((zf842 h).succLe b.2.2.1 s lt).resolve_right
      fun eq => noAdjacent h a b (eq ▸ s)⟩

theorem evenLT (h : d.ZF) {k l i e j n : M} (a : d.na k k l) (b : d.na i i e)
    (sn : (i = j ∧ e = n) ∨ (sc i j ∧ sc e n)) : E l n ↔ E k j := by
  rcases sn with ⟨rfl,rfl⟩|⟨sj,se⟩
  · exact doubleLT h a b
  · have ef : l = e ↔ k = i := by
      constructor
      · intro eq
        subst e
        exact (IU822Internal.JoinProof.position_unique (zf822 h)
          ((nat822 h _).mpr a.2.2.1)).unique
            ⟨_,(add822 h _ _ _).mpr a,.inl rfl⟩ ⟨_,(add822 h _ _ _).mpr b,.inl rfl⟩
      · intro eq
        subst i
        exact addUnique h a b
    exact (se l).trans ((or_congr (doubleLT h a b) ef).trans (sj k).symm)

theorem prefixValue {i f a : M} (hf : fn d.N d.N f) (ha : fn (el i) d.N a)
    (sa : sub a f) (j x : M) : ap a j x ↔ E j i ∧ ap f j x := by
  refine ⟨fun t => ⟨(apTyped ha.1 t).1,apSub sa t⟩,?_⟩
  rintro ⟨hj,t⟩
  obtain ⟨y,⟨_,ty⟩,_⟩ := ha.2 _ hj
  exact apUnique hf (apSub sa ty) t ▸ ty

theorem weaveHist (h : d.ZF) {x y f a b r i j e n : M}
    (hx : fn d.N d.N x) (hy : fn d.N d.N y) (hf : fn d.N d.N f)
    (w : weave d x y f) (he : d.na i i e)
    (sn : (i = j ∧ e = n) ∨ (sc i j ∧ sc e n)) (hn : d.N n)
    (ha : fn (el j) d.N a) (ax : sub a x) (hb : fn (el i) d.N b) (by' : sub b y)
    (hr : fn (el n) d.N r) (rf : sub r f) : weave d a b r := by
  intro m v
  rw [prefixValue hf hr rf,w]
  by_cases nm : d.N m
  · obtain ⟨k,l,ak,rfl|s⟩ := position h nm
    · rw [evenLetter h ak, evenLetter h ak, prefixValue hx ha ax, evenLT h ak he sn]
    · rw [oddLetter h ak s, oddLetter h ak s, prefixValue hy hb by',
        oddLT h ak he s (sn.imp And.right And.right)]
  · refine iff_of_false (fun u => nm (natSub h hn _ u.1)) ?_
    rintro ⟨k,l,al,⟨rfl,_⟩|⟨s,_⟩⟩
    · exact nm al.2.2.1
    · exact nm (nextN h al.2.2.1 s)

end IU841.Link
