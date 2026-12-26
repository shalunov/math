import IU892DGame
import IU892DPairIter

/-! Legal plays depend only on the indicated initial segments. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace BM
variable {w c r f g h q i j k m n x y z a b s t U W : M}

variable {x' y' F A : M}

structure Alphabet (W w : M) : Prop where
  graph : Graph W w
  range : ∀ s, (∃ i, Get W i s) ↔ Word s w

theorem Alphabet.moves (h : Alphabet W w) (f : M) (hf : MapTo f w w) (hi : i ∈ₘ w) :
    ∃ a, Plays W f i a := by
  obtain ⟨n,hn⟩ := hf.total hi
  obtain ⟨a,ha⟩ := h.graph.2.1 n (hf.range hn)
  exact ⟨a,n,hn,ha⟩

theorem Alphabet.nameWord (h : Alphabet W w) (ha : Plays W f i a) : Word a w := by
  obtain ⟨n,_,hn⟩ := ha
  exact (h.range a).mp ⟨n,hn⟩

theorem Alphabet.unique (h : Alphabet W w) (hf : MapTo f w w)
    (ha : Plays W f i a) (hb : Plays W f i b) : a = b := by
  obtain ⟨n,hn,ha⟩ := ha
  obtain ⟨m,hm,hb⟩ := hb
  have e := hf.single hn hm
  subst m
  exact h.graph.2.2 _ _ _ ha hb

theorem Alphabet.move (Z : ZF M) (hw : Omega w) (h : Alphabet W w)
    (hf : MapTo f w w) (hi : i ∈ₘ w) (ht : Word t w) :
    ∃ g b, MapTo g w w ∧ AgreeBefore f g i ∧ Plays W g i b ∧ Sub t b ∧ ∃ k, Get b i k := by
  obtain ⟨b,hb,hsub,hlen⟩ := lengthen Z hw ht hi
  obtain ⟨n,hn⟩ := (h.range b).mpr hb
  obtain ⟨g,hg,ag,e⟩ := change_move Z hf hi (h.graph.domain hn)
  exact ⟨g,b,hg,ag,⟨n,e,hn⟩,hsub,hlen⟩

theorem play_ag (hi : i ∈ₘ w) (hg : MapTo g w w) (h : SameAt f g i) (hf : Plays W f i a) :
    Plays W g i a := by
  obtain ⟨n,hn,hW⟩ := hf
  obtain ⟨m,hm⟩ := hg.total hi
  have e := h n m hn hm
  subst m
  exact ⟨n,hm,hW⟩

theorem prev_ag (Z : ZF M) (hw : Omega w) (hi : i ∈ₘ w)
    (hg : MapTo g w w) (h : AgreeBefore f g i) (hf : Previous W s f i a) :
    Previous W s g i a := by
  rcases hf with t | ⟨k,hk,ha⟩
  · exact .inl t
  · exact .inr ⟨k,hk,play_ag (hw.closed Z hi _ (succ_hit hk)) hg (h k (succ_hit hk)) ha⟩

theorem prev_unique (Z : ZF M) (h : Alphabet W w) (hf : MapTo f w w)
    (ha : Previous W s f i a) (hb : Previous W s f i b) : a = b := by
  rcases ha with ⟨hz,h⟩ | ⟨k,hk,ha⟩
  · rcases hb with ⟨_,e⟩ | ⟨m,hm,_⟩
    · exact h.trans e.symm
    · exact (hz m (succ_hit hm)).elim
  · rcases hb with ⟨hz,_⟩ | ⟨m,hm,hb⟩
    · exact (hz k (succ_hit hk)).elim
    · have e := Pairing.pred_eq Z hk hm
      subst m
      exact h.unique hf ha hb

theorem valid_ag (Z : ZF M) (hw : Omega w) (hi : i ∈ₘ w)
    (hx' : MapTo x' w w) (hy' : MapTo y' w w) (ex : AgreeBefore x x' i)
    (ey : AgreeBefore y y' i) (v : ValidTo W s x y i) : ValidTo W s x' y' i := by
  intro k hk
  obtain ⟨⟨a,b,ha,hb,hsub,he⟩,⟨c,d,hc,hd,h⟩⟩ := v k hk
  have hkw := hw.closed Z hi k hk
  exact ⟨⟨a,b,prev_ag Z hw hkw hy' (ag_le ey (hw.transitive Z hi _ hk)) ha,
    play_ag hkw hx' (ex k hk) hb,hsub,he⟩,c,d,play_ag hkw hx' (ex k hk) hc,
    play_ag hkw hy' (ey k hk) hd,h⟩

theorem valid_next (hj : Succ j i) (v : ValidTo W s x y i)
    (h₁ : LegalI W s x y i) (h₂ : LegalII W x y i) : ValidTo W s x y j := by
  intro k hk
  rcases (hj k).mp hk with h | rfl
  · exact v k h
  · exact ⟨h₁,h₂⟩

theorem second_legal (Z : ZF M) (hw : Omega w) (hi : i ∈ₘ w)
    (loss : ¬ Payoff W s x y w c A) (v : ValidTo W s x y i)
    (h₁ : LegalI W s x y i) : LegalII W x y i := by
  by_contra bad
  refine loss ⟨?_,fun h => (bad (h i hi).2).elim⟩
  intro k hk h
  rcases hw.trichotomy Z hk hi with e | e | e
  · exact (v k e).1
  · exact e.symm ▸ h₁
  · exact (bad (h i e).2).elim

theorem follows_unique (Z : ZF M) (hc : CantorSpace c w) (alf : Alphabet W w)
    (hx : MapTo x w w) (v : ValidTo W s x y w) (ha : a ∈ₘ c) (hb : b ∈ₘ c)
    (fa : Follows W x w a) (fb : Follows W x w b) : a = b := by
  obtain ⟨_,_,h⟩ := hc
  have hA := (h _).mp ha
  have hB := (h _).mp hb
  apply Z.mapExt hA.1 hB.1
  intro i hi u d hu hd
  obtain ⟨_,t,_,ht,_,m,hm⟩ := (v i hi).1
  obtain ⟨r,hr,hsr⟩ := fa i hi
  obtain ⟨l,hl,hsl⟩ := fb i hi
  have e := alf.unique hx hr ht
  have e' := alf.unique hx hl ht
  subst r l
  exact (hA.single hu (sub_read hsr hm)).trans (hB.single (sub_read hsl hm) hd)

end BM
end IU.SmallTests
