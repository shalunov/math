import IU4102FreeLimitComparison
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D' : V}

theorem ReadPair.rank (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    {b : V} (prior : PriorLinks w a L W E S E' d z t t' X I Y I' f J J' b) : LinkedRank w a L W E S E' d z t t' X I Y I' f J J' b := by
  intro i F₀ F₁ bi jf jf'
  by_cases si : ∃ j, succ j i
  · obtain ⟨j,ji⟩ := si
    exact p.successor H bi jf jf' prior ji
  by_cases zb : void b
  · have e := emptyEq H zb p.zero.2
    subst b
    by_cases zi : void i
    · exact p.base H bi jf jf' zi
    · exact p.firstLimit H bi jf jf' ⟨zi,si⟩
  apply p.limit H bi jf jf' prior
  refine ⟨zb,?_⟩
  rintro ⟨c,cb⟩
  obtain ⟨j,ji,_⟩ := p.free.order.next H (leOrd p.height p.free.bounds.2.1)
    (leOrd p.height p.free.bounds.2.2) p.free.bounds.1 bi cb
  exact si ⟨j,ji⟩

theorem ReadPair.links (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D') :
    FreeLinks w a L W E S E' d z t t' X I Y I' f J J' := by
  obtain ⟨Bad,eBad⟩ := sep H d (fun b =>
      ¬ (LinkedRank w a L W E S E' d z t t' X I Y I' f J J' b ∧ LinkedRank w a L W E S E' d z t' t Y I' X I f J' J b))
    (.imp (both (linkedRankF 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 0)
      (linkedRankF 1 2 3 4 5 6 7 8 9 11 10 14 15 12 13 16 18 17 0)) .bot)
    (push w (push a (push L (push W (push E (push S (push E' (push d (push z (push t (push t' (push X (push I (push Y (push I' (push f (push J (fun _ => J'))))))))))))))))))
    (by intros; simp only [sat,andS,linkedRankS,push])
  have clean : void Bad := by
    apply Classical.byContradiction
    intro h
    obtain ⟨b,bB,min'⟩ := H.2.1 Bad h
    obtain ⟨bd,bad⟩ := (eBad b).mp bB
    have prior : PriorLinks w a L W E S E' d z t t' X I Y I' f J J' b := fun c cb =>
      Classical.byContradiction fun x => min' c cb
        ((eBad c).mpr ⟨(leOrd p.height p.free.bounds.2.2).1 b bd c cb,x⟩)
    exact bad ⟨p.rank H prior,p.swap.rank H prior.swap⟩
  intro b i F₀ F₁ bi jf jf'
  exact Classical.byContradiction fun no => clean b ((eBad b).mpr
    ⟨(typed p.free.order.dom bi).1,fun pair => no (pair.1 i F₀ F₁ bi jf jf')⟩)


end IU4102.Native
