import IU844ClopenCodes
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c H F code o z b U V x y i j k t coin n L L' : M}
set_option maxHeartbeats 24500000
set_option maxRecDepth 5400

def EncodeWord (w c H code z o L i a : M) : Prop :=
  (∃ s V l, App code s i ∧ App L s V ∧ Name w c H code o l V ∧ Succ l a) ∨
    (a = z ∧ ¬ ∃ s V, App code s i ∧ App L s V)

def OfferName (w c H code o k L : M) : Prop :=
  ∃ f, f ∈ᵐ H ∧ App code f k ∧
    ∀ p, p ∈ᵐ L ↔ ∃ s V i a l, Ordered s V p ∧ App code s i ∧ App f i a ∧
      Succ l a ∧ Name w c H code o l V

theorem OfferName.unique (r : OfferName w c H code o k L) (r' : OfferName w c H code o k L')
    (zf : ZF M) (inj : InjectiveGraph code) : L = L' := by
  obtain ⟨f,_,fk,hf⟩ := r
  obtain ⟨g,_,gk,hg⟩ := r'
  obtain rfl := inj f g k fk gk
  exact zf.ext L L' fun p => (hf p).trans (hg p).symm

theorem FO.encodeWord (w c H code z o L : M) : Internal₂ (EncodeWord w c H code z o L) := by
  intro α x y hx hy
  unfold EncodeWord
  repeat' first | apply FO.name | apply FO.succ | in_step

theorem FO.offerName (w c H code o : M) : Internal₂ (OfferName w c H code o) := by
  intro α x y hx hy
  unfold OfferName
  repeat' first | apply FO.name | apply FO.succ | in_step

theorem Legal.number (h : Legal w c n L) (zf : ZF M) (hw : Omega w)
    (hc : Cantor w c) (hf : Fair w c coin) (hist : Histories w H)
    (mc : Maps code H w) (inj : InjectiveGraph code) (ez : EmptySet z) (so : Succ z o) :
    ∃ k, k ∈ᵐ w ∧ OfferName w c H code o k L := by
  obtain ⟨_,_,_,m,bits,W,_,_,_,_,_,mw,two,fs,_,_,gl,op,_⟩ := h
  obtain ⟨d,hd,bound⟩ := hf.wordBound zf hw mw two hist mc
  have tot : ∀ i, i ∈ᵐ d → ∃ a, a ∈ᵐ w ∧ EncodeWord w c H code z o L i a := by
    intro i _
    by_cases hit : ∃ s V, App code s i ∧ App L s V
    · obtain ⟨s,V,cs,sv⟩ := hit
      obtain ⟨l,hl,name⟩ := (op s V sv).number zf hw hc hf hist mc inj ez so
      obtain ⟨a,sa,aw⟩ := hw.1.2 l hl
      exact ⟨a,aw,.inl ⟨s,V,l,cs,sv,name,sa⟩⟩
    · exact ⟨z,zf.zmem hw ez,.inr ⟨rfl,hit⟩⟩
  obtain ⟨f,mf,rf⟩ := zf.leastGraph hw (FO.encodeWord w c H code z o L) d tot
  have fh := (hist f).2 ⟨d,hd,mf⟩
  obtain ⟨k,fk⟩ := mc.1.total fh
  refine ⟨k,mc.2 f k fh fk,f,fh,fk,fun p => ⟨?_,?_⟩⟩
  · intro hp
    obtain ⟨s,V,sw,sv⟩ := gl.1 p hp
    have ms := (fs s).1 sw
    have sh := (hist s).2 ⟨m,mw,ms.widen (two.sub zf hw)⟩
    obtain ⟨i,cs⟩ := mc.1.total sh
    obtain ⟨a,fa⟩ := mf.1.total (bound s i ms cs)
    rcases rf i a fa with ⟨s',V',l,cs',sv',nm,sa⟩|⟨_,no⟩
    · obtain rfl := inj s s' i cs cs'
      obtain rfl := gl.unique (x := s) (y := V) ⟨p,hp,sv⟩ sv'
      exact ⟨s,V,i,a,l,sv,cs,fa,sa,nm⟩
    · exact absurd ⟨s,V,cs,p,hp,sv⟩ no
  · rintro ⟨s,V,i,a,l,sv,cs,fa,sa,nm⟩
    rcases rf i a fa with ⟨s',V',l',cs',sv',nm',sa'⟩|⟨e,_⟩
    · obtain rfl := inj s s' i cs cs'
      obtain rfl := zf.succInject sa sa'
      obtain rfl := nm.unique nm' zf inj
      obtain ⟨p',hp',ord⟩ := sv'
      exact zf.ordered_unique ord sv ▸ hp'
    · exact absurd (e ▸ sa.mem) (ez l)

theorem Legal.support (h : Legal w c n L) (zf : ZF M) :
    ∃ V, Support L V := by
  obtain ⟨_,_,_,m,b,W,_,_,_,_,_,_,⟨z,o,_,so,sb⟩,fs,_,_,gl,_⟩ := h
  obtain ⟨f,⟨mf,_⟩,_⟩ := zf.marked m w so sb
  obtain ⟨V,app⟩ := gl.total ((fs f).2 mf)
  exact ⟨V,f,app⟩

theorem Legal.clopen (h : Legal w c n L) (r : Support L V) : Clopen w c V := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,op,_⟩ := h
  obtain ⟨s,app⟩ := r
  exact op _ _ app

end IU844
