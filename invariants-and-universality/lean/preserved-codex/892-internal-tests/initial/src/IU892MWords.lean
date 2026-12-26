import IU892MSentence

/-! The internal cylinder basis. Foundation compares any two of the
model's natural numbers. Thus two finite prefixes of one actual real
have a common extension among the two prefixes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

variable {w i j k s t x c : M}

def Comparable (i j : M) := i ∈ₘ j ∨ i = j ∨ j ∈ₘ i

theorem D.Comparable {α : Type*} (i j : α) :
    D fun e : α → M => Comparable (e i) (e j) := by
  unfold IU.SmallTests.Comparable
  apply D.disj; apply D.atom; apply D.disj; apply D.eq; apply D.atom

theorem Comparable.swap (h : Comparable i j) : Comparable j i := by
  rcases h with h | h | h
  · exact .inr (.inr h)
  · exact .inr (.inl h.symm)
  · exact .inl h

theorem Omega.trichotomy (Z : ZF M) (hw : Omega w) (hi : i ∈ₘ w) (hj : j ∈ₘ w) :
    Comparable i j := by
  by_contra hn
  obtain ⟨a,ha⟩ := Z.cut w (fun e => ∃ b, b ∈ₘ e (param w) ∧ ¬ Comparable (e arg) b)
    (by apply D.ex; apply D.conj; apply D.atom; apply D.neg; apply D.Comparable)
  change ∀ m, m ∈ₘ a ↔ m ∈ₘ w ∧ ∃ b, b ∈ₘ w ∧ ¬ Comparable m b at ha
  obtain ⟨m,hm,hmin⟩ := Z.foundation a ⟨i,(ha i).mpr ⟨hi,j,hj,hn⟩⟩
  obtain ⟨hmw,b,hbw,hmb⟩ := (ha m).mp hm
  obtain ⟨d,hd⟩ := Z.cut w (fun e => ¬ Comparable (e (param m)) (e arg))
    (by apply D.neg; apply D.Comparable)
  change ∀ l, l ∈ₘ d ↔ l ∈ₘ w ∧ ¬ Comparable m l at hd
  obtain ⟨l,hl,hlmin⟩ := Z.foundation d ⟨b,(hd b).mpr ⟨hbw,hmb⟩⟩
  obtain ⟨hlw,hml⟩ := (hd l).mp hl
  have smaller {m' l' : M} (h : ¬ Comparable m' l') (hm' : m' ∈ₘ w)
      (hc : ∀ r, r ∈ₘ m' → Comparable r l') : Sub m' l' := by
    intro r hr
    rcases hc r hr with hrl | he | hlr
    · exact hrl
    · subst r
      exact (h (.inr (.inr hr))).elim
    · exact (h (.inr (.inr (hw.transitive Z hm' _ hr _ hlr)))).elim
  have le : Sub m l := smaller hml hmw (by
    intro r hr
    by_contra he
    exact hmin r hr ((ha r).mpr ⟨hw.closed Z hmw r hr,l,hlw,he⟩))
  have ge : Sub l m := smaller (fun h => hml h.swap) hlw (by
    intro r hr
    by_contra he
    exact hlmin r hr ((hd r).mpr ⟨hw.closed Z hlw r hr,fun h => he h.swap⟩))
  exact hml (.inr (.inl (Z.ext fun r => ⟨le r,ge r⟩)))

theorem prefixes_sub (Z : ZF M) (hs : Graph s i) (ht : Graph t j)
    (hx : SingleVal x) (h₁ : Sub s x) (h₂ : Sub t x) (he : Sub i j) : Sub s t := by
  intro p hp
  obtain ⟨k,v,hk,hop⟩ := hs.1 p hp
  obtain ⟨u,q,hq,hm⟩ := ht.2.1 k (he k hk)
  have e := hx k v u ⟨p,hop,h₁ p hp⟩ ⟨q,hq,h₂ q hm⟩
  subst u
  exact Z.uniqOp hq hop ▸ hm

theorem common_word (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hx : x ∈ₘ c) (hs : Word s w) (ht : Word t w) (hsx : Sub s x) (htx : Sub t x) :
    ∃ u, Word u w ∧ Sub s u ∧ Sub t u := by
  obtain ⟨_,_,h⟩ := hc
  have hx' := ((h x).mp hx).1.2.2
  obtain ⟨_,i,_,hi,hi'⟩ := id hs
  obtain ⟨_,j,_,hj,hj'⟩ := id ht
  rcases hw.trichotomy Z hi hj with he | he | he
  · exact ⟨t,ht,prefixes_sub Z hi'.1 hj'.1 hx' hsx htx (hw.transitive Z hj _ he),fun _ h => h⟩
  · subst j
    exact ⟨t,ht,prefixes_sub Z hi'.1 hj'.1 hx' hsx htx (fun _ h => h),fun _ h => h⟩
  · exact ⟨s,hs,fun _ h => h,prefixes_sub Z hj'.1 hi'.1 hx' htx hsx (hw.transitive Z hi _ he)⟩

end IU.SmallTests
