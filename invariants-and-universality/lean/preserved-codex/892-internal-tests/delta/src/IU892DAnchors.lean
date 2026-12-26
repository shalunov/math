import IU892DRules

/-! Both games use the actual graph of words on the full model domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace BM
variable {w c r f g h q i j k m n x y z a b s t U W : M}

variable {F d : M}

theorem Alphabet.domain (Z : ZF M) (alf : Alphabet W w) (_hr : PowerOf r w w) :
    ∃ p e, ProductOf p w r ∧ (∀ a, a ∈ₘ e ↔ Word a w) := by
  obtain ⟨p,hp⟩ := Z.product w r
  obtain ⟨e,he⟩ := Z.repl w (fun i a => Get W i a) (D.Get (par W) fstV sndV).two
    (fun i hi => by
      obtain ⟨a,ha⟩ := alf.graph.2.1 _ hi
      exact ⟨a,ha,fun _ h => alf.graph.2.2 _ _ _ h ha⟩)
  refine ⟨p,e,hp,fun a => (he a).trans (Iff.trans ?_ (alf.range a))⟩
  exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,alf.graph.domain h,h⟩⟩

theorem first_bank (Z : ZF M) (alf : Alphabet W w) (hr : PowerOf r w w) (F s : M) :
    ∃ U, ∀ i f a, i ∈ₘ w → MapTo f w w →
      (HasBoth U i f a ↔ FirstWord W s F i f a) := by
  obtain ⟨p,e,hp,he⟩ := alf.domain Z hr
  obtain ⟨d,hd⟩ := Z.product p e
  obtain ⟨U,_,hu⟩ := Z.relation hd (fun v => ∃ i f, OP (v fstV) i f ∧
      FirstWord (v (par W)) (v (par s)) (v (par F)) i f (v sndV))
    (by apply D.ex; apply D.ex; apply D.conj; apply D.OP; apply D.FirstWord)
  refine ⟨U,fun i f a hi hf => ?_⟩
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨_,_,j,g,hg,hx⟩ := (hu _ _).mp h
    obtain ⟨rfl,rfl⟩ := hb.inj hg
    exact hx
  · intro h
    obtain ⟨b,hb⟩ := Z.op i f
    obtain ⟨x,hx,hv,hax⟩ := h
    exact ⟨b,hb,(hu _ _).mpr ⟨hp.get hi ((hr _).mpr hf) hb,
      (he _).mpr (alf.nameWord hax),i,f,hb,x,hx,hv,hax⟩⟩

theorem prev_word (alf : Alphabet W w) (hs : Word s w)
    (h : Previous W s f i a) : Word a w := by
  rcases h with ⟨_,rfl⟩ | ⟨k,_,e⟩
  · exact hs
  · exact alf.nameWord e

theorem second_bank (Z : ZF M) (alf : Alphabet W w) (hr : PowerOf r w w) (F : M)
    (hs : Word s w) :
    ∃ U, ∀ i f a, i ∈ₘ w → MapTo f w w →
      (HasBoth U i f a ↔ SecondWord W s F i f a) := by
  obtain ⟨p,e,hp,he⟩ := alf.domain Z hr
  obtain ⟨d,hd⟩ := Z.product p e
  obtain ⟨U,_,hu⟩ := Z.relation hd (fun v => ∃ i f, OP (v fstV) i f ∧
      SecondWord (v (par W)) (v (par s)) (v (par F)) i f (v sndV))
    (by apply D.ex; apply D.ex; apply D.conj; apply D.OP; apply D.SecondWord)
  refine ⟨U,fun i f a hi hf => ?_⟩
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨_,_,j,g,hg,hx⟩ := (hu _ _).mp h
    obtain ⟨rfl,rfl⟩ := hb.inj hg
    exact hx
  · intro h
    obtain ⟨b,hb⟩ := Z.op i f
    obtain ⟨y,hy,hv,ha⟩ := h
    exact ⟨b,hb,(hu _ _).mpr ⟨hp.get hi ((hr _).mpr hf) hb,
      (he _).mpr (prev_word alf hs ha),i,f,hb,y,hy,hv,ha⟩⟩

theorem base_script (Z : ZF M) (hw : Omega w) : ∃ f, MapTo f w w := by
  obtain ⟨z,_,hz⟩ := hw.1.1
  obtain ⟨f,⟨hf,_⟩,_⟩ := Z.constScript hz
  exact ⟨f,hf⟩

theorem empty_in (Z : ZF M) (hw : Omega w) (hi : EmptySet i) : i ∈ₘ w := by
  obtain ⟨z,hz,h⟩ := hw.1.1
  exact Z.uniqEmpty hz hi ▸ h

end BM
end IU.SmallTests
