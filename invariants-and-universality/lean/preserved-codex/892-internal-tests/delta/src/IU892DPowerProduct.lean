import IU892MCategory
import IU892DAvoidCard

/-! Finiteness of internal products. Remove the last point of one
enumeration, apply internal induction to the smaller rectangle,
then append the disjoint final row. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w i j k a b x s T H P t h : M}

theorem card_empty (hi : EmptySet i) (ha : CardAs i a) : EmptySet a := by
  obtain ⟨f,hf,_,honto⟩ := ha
  intro y hy
  obtain ⟨u,hu⟩ := honto y hy
  exact hi _ (hf.1.domain hu)

theorem empty_card (hi : EmptySet i) (ha : EmptySet a) : CardAs i a :=
  ⟨i,hi.map a,fun _ _ _ ⟨p,_,hp⟩ => (hi p hp).elim,fun y hy => (ha y hy).elim⟩

theorem card_peel (Z : ZF M) (hj : Succ j i) (ha : CardAs j a) :
    ∃ u x, CardAs i u ∧ ¬ x ∈ₘ u ∧ ∀ y, y ∈ₘ a ↔ y ∈ₘ u ∨ y = x := by
  obtain ⟨f,hf,hfi,hfo⟩ := ha
  obtain ⟨g,x,hg,hx,he⟩ := Pairing.unextend Z hf hj
  obtain ⟨q,hq⟩ := Z.op i x
  have hix : Get f i x := ⟨q,hq,(he q).mpr (.inr hq)⟩
  have sub {m y : M} (h : Get g m y) : Get f m y := by
    obtain ⟨p,hp,h⟩ := h
    exact ⟨p,hp,(he p).mpr (.inl h)⟩
  obtain ⟨u,hu⟩ := Z.cut a (fun v => ¬ v arg = v (param x)) (by apply D.neg; apply D.eq)
  change ∀ y, y ∈ₘ u ↔ y ∈ₘ a ∧ y ≠ x at hu
  refine ⟨u,x,⟨g,⟨hg.1,?bnd⟩,fun _ _ _ h h' => hfi _ _ _ (sub h) (sub h'),?onto⟩,
    fun h => ((hu x).mp h).2 rfl,?mem⟩
  case bnd =>
    intro m y h
    refine (hu y).mpr ⟨hg.range h,fun eq => ?_⟩
    subst y
    have em := hfi _ _ _ (sub h) hix
    exact Z.irrefl i (em ▸ hg.1.domain h)
  case onto =>
    intro y hy
    obtain ⟨hya,hne⟩ := (hu y).mp hy
    obtain ⟨m,p,hp,h⟩ := hfo y hya
    rcases (he p).mp h with h | h
    · exact ⟨m,p,hp,h⟩
    · exact (hne (hp.inj h).2).elim
  case mem =>
    intro y
    rw [hu y]
    constructor
    · intro h
      by_cases e : y = x
      · exact .inr e
      · exact .inl ⟨h,e⟩
    · rintro (h|rfl)
      · exact h.1
      · exact hx

theorem finite_disjoint_join (Z : ZF M) (hw : Omega w) (hk : k ∈ₘ w)
    (ha : CardAs k a) (hi : i ∈ₘ w) (hb : CardAs i b) (hd : DisjointIn a b)
    (hs : JoinSet s a b) : ∃ n, n ∈ₘ w ∧ CardAs n s := by
  refine hw.induct Z (fun e => ∀ B S, CardAs (e arg) B → DisjointIn (e (param a)) B →
    JoinSet S (e (param a)) B → ∃ n, n ∈ₘ e (param w) ∧ CardAs n S)
    (by apply D.all; apply D.all; apply D.imp; apply D.CardAs; apply D.imp; apply D.DisjointIn
        apply D.imp; apply D.JoinSet; apply D.ex; apply D.conj; apply D.atom; apply D.CardAs)
    ?_ ?_ i hi b s hb hd hs
  · intro z hz B S hB _ hS
    have he := card_empty hz hB
    change JoinSet S a B at hS
    have eq : S = a := Z.ext fun y => (hS y).trans
      ⟨fun h => h.resolve_right (he y),Or.inl⟩
    exact ⟨k,hk,eq.symm ▸ ha⟩
  · intro m l _ hl ih B S hB hdis hS
    change JoinSet S a B at hS
    obtain ⟨U,y,hU,hny,he⟩ := card_peel Z hl hB
    obtain ⟨v,hv⟩ := Z.join a U
    obtain ⟨r,hr,hc⟩ := ih U v hU (fun x hx h => hdis x hx ((he x).mpr (.inl h))) hv
    obtain ⟨p,hp⟩ := Z.succ r
    refine ⟨p,hw.1.2 _ _ hr hp,Avoid.append_card Z hc hp (i := y) ?_ ?_⟩
    · intro h
      exact ((hv y).mp h).elim (fun h => hdis _ h ((he y).mpr (.inr rfl))) hny
    · intro x
      rw [hS x,he x,hv x,or_assoc]

theorem row_card (Z : ZF M) (hs : Singleton s x) (hh : CardAs h H)
    (hp : ProductOf P s H) : CardAs h P := by
  obtain ⟨f,hf,hfi,hfo⟩ := hh
  obtain ⟨g,hg,he⟩ := Z.makeMap h P (fun e => ∃ y, Get (e (par f)) (e fstV) y ∧
    OP (e sndV) (e (par x)) y) (by apply D.ex; apply D.conj; apply D.Get; apply D.OP) (by
      intro i hi
      obtain ⟨y,hy⟩ := hf.total hi
      obtain ⟨p,hp'⟩ := Z.op x y
      refine ⟨p,⟨hp.get ((hs x).mpr rfl) (hf.range hy) hp',y,hy,hp'⟩,?_⟩
      rintro q ⟨_,z,hz,hq⟩
      have eq := hf.single hz hy
      subst z
      exact Z.uniqOp hq hp')
  change ∀ i p, Get g i p → ∃ y, Get f i y ∧ OP p x y at he
  refine ⟨g,hg,?_,?_⟩
  · intro i j p hi hj
    obtain ⟨y,hy,hy'⟩ := he _ _ hi
    obtain ⟨z,hz,hz'⟩ := he _ _ hj
    exact hfi i j y hy ((hz'.inj hy').2 ▸ hz)
  · intro p h
    obtain ⟨u,y,hu,hy,hp'⟩ := (hp p).mp h
    have eu := (hs u).mp hu
    subst u
    obtain ⟨i,hi⟩ := hfo y hy
    obtain ⟨q,hq⟩ := hg.total (hf.1.domain hi)
    obtain ⟨z,hz,heq⟩ := he _ _ hq
    have ez := hf.single hz hi
    subst z
    exact ⟨i,Z.uniqOp heq hp' ▸ hq⟩

theorem product_card (Z : ZF M) (hw : Omega w)
    (ht : t ∈ₘ w) (htc : CardAs t T) (hh : h ∈ₘ w) (hhc : CardAs h H)
    (hp : ProductOf P T H) : ∃ n, n ∈ₘ w ∧ CardAs n P := by
  refine hw.induct Z (fun e => ∀ X Y, CardAs (e arg) X → ProductOf Y X (e (param H)) →
    ∃ n, n ∈ₘ e (param w) ∧ CardAs n Y)
    (by apply D.all; apply D.all; apply D.imp; apply D.CardAs; apply D.imp; apply D.ProductOf
        apply D.ex; apply D.conj; apply D.atom; apply D.CardAs) ?_ ?_ t ht T P htc hp
  · intro z hz X Y hX hY
    obtain ⟨e,he,hew⟩ := hw.1.1
    refine ⟨e,hew,empty_card he ?_⟩
    intro y hy
    obtain ⟨v,_,hv,_⟩ := (hY y).mp hy
    exact card_empty hz hX v hv
  · intro i j _ hj ih X Y hX hY
    obtain ⟨U,x,hU,hn,he⟩ := card_peel Z hj hX
    obtain ⟨s,hs⟩ := Z.sing x
    obtain ⟨v,hv⟩ := Z.product U H
    obtain ⟨r,hr⟩ := Z.product s H
    obtain ⟨k,hk,hkv⟩ := ih U v hU hv
    refine finite_disjoint_join Z hw hk hkv hh (row_card Z hs hhc hr) ?_ ?_
    · intro p hp hp'
      obtain ⟨u,_,hu,_,hop⟩ := (hv p).mp hp
      obtain ⟨l,_,hl,_,hop'⟩ := (hr p).mp hp'
      have eq := (hop.inj hop').1.trans ((hs l).mp hl)
      exact hn (eq ▸ hu)
    · intro p
      constructor
      · intro hy
        obtain ⟨u,y,hu,hy,hop⟩ := (hY p).mp hy
        rcases (he u).mp hu with hu | hu
        · exact .inl (hv.get hu hy hop)
        · exact .inr (hr.get ((hs u).mpr hu) hy hop)
      · rintro (h|h)
        · obtain ⟨u,y,hu,hy,hop⟩ := (hv p).mp h
          exact hY.get ((he u).mpr (.inl hu)) hy hop
        · obtain ⟨u,y,hu,hy,hop⟩ := (hr p).mp h
          exact hY.get ((he u).mpr (.inr ((hs u).mp hu))) hy hop

#check card_peel
#check finite_disjoint_join
#check product_card
#print axioms card_empty
#print axioms empty_card
#print axioms card_peel
#print axioms finite_disjoint_join
#print axioms row_card
#print axioms product_card
end DMeasure
end IU.SmallTests
