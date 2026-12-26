import IU892DPairDiagonal

/-! Appending one natural number to a model-finite script.
The previous graph is recovered by removing the last ordered pair. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests.Pairing
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w t x y z n m b : M}

def Scripts (t w : M) : Prop :=
  ∀ x, x ∈ₘ t ↔ ∃ n, n ∈ₘ w ∧ MapTo x n w

theorem scripts_set (Z : ZF M) (hw : Omega w) : ∃ t, Scripts t w := by
  obtain ⟨p,hp⟩ := Z.product w w
  obtain ⟨u,hu⟩ := Z.power p
  obtain ⟨t,ht⟩ := Z.cut u (fun e => ∃ n, n ∈ₘ e (param w) ∧ MapTo (e arg) n (e (param w)))
    (by apply D.ex; apply D.conj; apply D.atom; apply D.MapTo)
  refine ⟨t,fun x => (ht x).trans ⟨And.right,fun h => ⟨(hu x).mpr ?_,h⟩⟩⟩
  obtain ⟨n,hn,hx⟩ := h
  intro p' hp'
  obtain ⟨i,b,hi,e⟩ := hx.1.1 p' hp'
  exact hp.get (hw.closed Z hn i hi) (hx.range ⟨p',e,hp'⟩) e

def Extend (y x n b : M) : Prop :=
  ∀ p, p ∈ₘ y ↔ p ∈ₘ x ∨ OP p n b

theorem extendD (y x n b : α) :
    D fun e : α → M => Extend (e y) (e x) (e n) (e b) := by
  unfold Extend
  apply D.all; apply D.iff; apply D.atom; apply D.disj; apply D.atom; apply D.OP

theorem extend (Z : ZF M) (x n b : M) : ∃ y, Extend y x n b := by
  obtain ⟨p,hp⟩ := Z.op n b
  obtain ⟨s,hs⟩ := Z.sing p
  obtain ⟨y,hy⟩ := Z.join x s
  exact ⟨y,fun q => (hy q).trans (or_congr Iff.rfl ((hs q).trans
    ⟨fun e => e.symm ▸ hp,fun h => Z.uniqOp h hp⟩))⟩

theorem extend_map (Z : ZF M) (hx : MapTo x n w) (hb : b ∈ₘ w) (hm : Succ m n)
    (he : Extend y x n b) : MapTo y m w := by
  have read (i a : M) : Get y i a ↔ Get x i a ∨ (i = n ∧ a = b) := by
    constructor
    · rintro ⟨p,hp,h⟩
      rcases (he p).mp h with h' | h'
      · exact .inl ⟨p,hp,h'⟩
      · exact .inr (hp.inj h')
    · rintro (⟨p,hp,h⟩|⟨rfl,rfl⟩)
      · exact ⟨p,hp,(he p).mpr (.inl h)⟩
      · obtain ⟨p,hp⟩ := Z.op i a
        exact ⟨p,hp,(he p).mpr (.inr hp)⟩
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro p hp
    rcases (he p).mp hp with h | h
    · obtain ⟨i,a,hi,hp⟩ := hx.1.1 p h
      exact ⟨i,a,(hm i).mpr (.inl hi),hp⟩
    · exact ⟨n,b,(hm n).mpr (.inr rfl),h⟩
  · intro i hi
    rcases (hm i).mp hi with h | h
    · obtain ⟨a,ha⟩ := hx.total h
      exact ⟨a,(read i a).mpr (.inl ha)⟩
    · exact ⟨b,(read i b).mpr (.inr ⟨h,rfl⟩)⟩
  · intro i a c ha hc
    rcases (read i a).mp ha with h | ⟨e,h⟩ <;>
      rcases (read i c).mp hc with h' | ⟨e',h'⟩
    · exact hx.single h h'
    · subst i
      exact (Z.irrefl n (hx.1.domain h)).elim
    · subst i
      exact (Z.irrefl n (hx.1.domain h')).elim
    · exact h.trans h'.symm
  · intro i a ha
    rcases (read i a).mp ha with h | ⟨_,h⟩
    · exact hx.range h
    · exact h.symm ▸ hb

theorem unextend (Z : ZF M) (hy : MapTo y m w) (hm : Succ m n) :
    ∃ x b, MapTo x n w ∧ b ∈ₘ w ∧ Extend y x n b := by
  obtain ⟨b,hb⟩ := hy.total ((hm n).mpr (.inr rfl))
  obtain ⟨x,hx⟩ := Z.cut y (fun e => ¬ OP (e arg) (e (param n)) (e (param b)))
    (by apply D.neg; apply D.OP)
  change ∀ p, p ∈ₘ x ↔ p ∈ₘ y ∧ ¬ OP p n b at hx
  have sub (i a : M) (h : Get x i a) : Get y i a := by
    obtain ⟨p,hp,h⟩ := h
    exact ⟨p,hp,((hx p).mp h).1⟩
  refine ⟨x,b,⟨⟨?_,?_,fun i a c h g => hy.single (sub i a h) (sub i c g)⟩,
    fun i a h => hy.range (sub i a h)⟩,hy.range hb,?_⟩
  · intro p hp
    obtain ⟨h,h'⟩ := (hx p).mp hp
    obtain ⟨i,a,hi,he⟩ := hy.1.1 p h
    rcases (hm i).mp hi with e | e
    · exact ⟨i,a,e,he⟩
    · subst i
      have eq : a = b := hy.single ⟨p,he,h⟩ hb
      exact (h' (eq ▸ he)).elim
  · intro i hi
    obtain ⟨a,p,hp,h⟩ := hy.total ((hm i).mpr (.inl hi))
    refine ⟨a,p,hp,(hx p).mpr ⟨h,fun he => ?_⟩⟩
    exact Z.irrefl n ((hp.inj he).1 ▸ hi)
  · intro p
    constructor
    · intro hp
      by_cases h : OP p n b
      · exact .inr h
      · exact .inl ((hx p).mpr ⟨hp,h⟩)
    · rintro (h|h)
      · exact ((hx p).mp h).1
      · exact (h.read Z y).mp hb

#check unextend
#print axioms scripts_set
#print axioms extendD
#print axioms extend
#print axioms extend_map
#print axioms unextend
end IU.SmallTests.Pairing
