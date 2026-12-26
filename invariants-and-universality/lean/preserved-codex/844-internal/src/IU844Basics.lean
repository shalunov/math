import IU844Statement
import IU844Sep

namespace IU844
universe u
variable {M : Type u} [L.Structure M]

theorem Sub.refl (a : M) : Sub a a := fun _ h => h

theorem Sub.trans {a b c : M} (hab : Sub a b) (hbc : Sub b c) : Sub a c :=
  fun x hx => hbc x (hab x hx)

theorem Pair.left {x y p : M} (h : Pair x y p) : x ∈ᵐ p := (h x).2 (.inl rfl)
theorem Pair.right {x y p : M} (h : Pair x y p) : y ∈ᵐ p := (h y).2 (.inr rfl)

theorem Pair.eq_first {x y a b p : M} (h : Pair x y p) (k : Pair a b p)
    (hx : x = a) : y = b := by
  subst a
  rcases (k y).1 h.right with hy | hy
  · rcases (h b).1 k.right with hb | hb
    · exact hy.trans hb.symm
    · exact hb.symm
  · exact hy

theorem Ordered.inj {x y a b p : M} (h : Ordered x y p) (g : Ordered a b p) :
    x = a ∧ y = b := by
  obtain ⟨s,t,hs,ht,hp⟩ := h
  obtain ⟨u,v,hu,hv,gp⟩ := g
  have has : a ∈ᵐ s := by
    rcases (gp s).1 hp.left with rfl|rfl
    · exact hu.left
    · exact hv.left
  have hax : a = x := ((hs a).1 has).elim id id
  subst a
  refine ⟨rfl,?_⟩
  rcases (gp t).1 hp.right with e|e
  · subst u
    have hy : y = x := ht.eq_first hu rfl
    rcases (hp v).1 gp.right with e|e
    · subst v
      exact hy.trans (hs.eq_first hv rfl)
    · subst v
      exact ht.eq_first hv rfl
  · subst v
    exact ht.eq_first hv rfl

theorem Graph.domain {f X x y : M} (h : Graph f X) (a : App f x y) : x ∈ᵐ X := by
  obtain ⟨p,hp,hxy⟩ := a
  obtain ⟨z,w,hz,hw⟩ := h.1 p hp
  exact (hw.inj hxy).1 ▸ hz

theorem Graph.unique {f X x y z : M} (h : Graph f X) (a : App f x y) (b : App f x z) :
    y = z := (h.2 x (h.domain a)).unique a b

theorem Graph.total {f X x : M} (h : Graph f X) (hx : x ∈ᵐ X) :
    ∃ y, App f x y := (h.2 x hx).exists

namespace ZF
variable (h : ZF M)
include h

theorem extSub {a b : M} (ab : Sub a b) (ba : Sub b a) : a = b :=
  h.ext a b fun x => ⟨ab x,ba x⟩

theorem ordered (x y : M) : ∃ p, Ordered x y p := by
  obtain ⟨s,hs⟩ := h.pairing x x
  obtain ⟨t,ht⟩ := h.pairing x y
  obtain ⟨p,hp⟩ := h.pairing s t
  exact ⟨p,s,t,hs,ht,hp⟩

theorem pair_unique {x y s t : M} (p : Pair x y s) (q : Pair x y t) : s = t :=
  h.ext s t fun z => (p z).trans (q z).symm

theorem ordered_unique {x y s t : M} (p : Ordered x y s) (q : Ordered x y t) : s = t := by
  obtain ⟨a,b,ha,hb,hs⟩ := p
  obtain ⟨c,d,hc,hd,ht⟩ := q
  obtain rfl := h.pair_unique ha hc
  obtain rfl := h.pair_unique hb hd
  exact h.pair_unique hs ht

theorem image {f X Y : M} (hf : Maps f X Y) (a : M) : ∃ b, Image f a b := by
  obtain ⟨s,hs⟩ := h.imageIn f a Y
  refine ⟨s,fun y => (hs y).trans ⟨And.right,?_⟩⟩
  rintro ⟨x,hx,hfxy⟩
  exact ⟨hf.2 x y (hf.1.domain hfxy) hfxy, x,hx,hfxy⟩

theorem preimage {f X : M} (hf : Graph f X) (b : M) : ∃ a, Preimage f b a := by
  have hd : PredD (fun v : Fin 1 → M => ∃ y, y ∈ᵐ b ∧ App f (v 0) y) := by
    repeat' first | apply FO.app | fol_step
  obtain ⟨a,ha⟩ := h.sep (fun x => ∃ y, y ∈ᵐ b ∧ App f x y) X hd
  refine ⟨a,fun x => (ha x).trans ⟨And.right,?_⟩⟩
  rintro ⟨y,hy,hfxy⟩
  exact ⟨hf.domain hfxy, y,hy,hfxy⟩

theorem not_mem_self (x : M) : ¬ x ∈ᵐ x := by
  intro hx
  obtain ⟨s,hs⟩ := h.pairing x x
  obtain ⟨y,hy,hd⟩ := h.foundation s ⟨x,hs.left⟩
  have e := ((hs y).1 hy).elim id id
  subst y
  exact hd x hx hy

theorem one_member {w o : M} (hw : Omega w) (ho : UnitMass w o) : InhabitedSet o := by
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨e,he,hew⟩ := hw.1.2 z hzw
  obtain ⟨r,hr⟩ := h.ordered z e
  have hze := (he z).2 (.inr rfl)
  exact ⟨r,(ho r).2 ⟨z,e,⟨hzw,hew,⟨z,hze⟩,hr⟩,hze⟩⟩

end ZF

variable {w X Y D μ A B c q coin τ : M}

theorem FullLaw.graph (h : FullLaw w Y μ) :
    ∀ a, Sub a Y → ∃! b, App μ a b := by
  obtain ⟨D,hD,hμ⟩ := h
  exact fun a ha => hμ.2.1.2 a ((hD a).2 ha)

theorem FullLaw.mono (h : FullLaw w Y μ) (zf : ZF M)
    (hAB : Sub A B) (hBY : Sub B Y) {a b : M} (ha : App μ A a) (hb : App μ B b) :
    Sub a b := by
  obtain ⟨D,hD,hμ⟩ := h
  obtain ⟨e,he⟩ := zf.diff B A
  have hd : Disj A e := fun x hx hxe => ((he x).1 hxe).2 hx
  have hu : Union A e B := by
    intro x
    constructor
    · intro hx
      by_cases hxa : x ∈ᵐ A
      · exact .inl hxa
      · exact .inr ((he x).2 ⟨hx,hxa⟩)
    · exact fun h => h.elim (hAB x) (fun hxe => ((he x).1 hxe).1)
  have heD := (hD e).2 (fun x hx => hBY x ((he x).1 hx).1)
  obtain ⟨d,hd'⟩ := hμ.2.1.total heD
  have hsum := hμ.2.2.2.2.1 A e B a d b ((hD A).2 (hAB.trans hBY)) heD hd hu ha hd' hb
  exact fun r hr => (hsum r).2 (.inl hr)

theorem FullLaw.sub_null (h : FullLaw w Y μ) (zf : ZF M)
    (hAB : Sub A B) (hBY : Sub B Y) (hb : Null μ B) : Null μ A := by
  obtain ⟨b,hb,eb⟩ := hb
  obtain ⟨a,ha⟩ := (h.graph A (hAB.trans hBY)).exists
  exact ⟨a,ha,fun r hr => eb r (h.mono zf hAB hBY ha hb r hr)⟩

theorem Image.subset {f S T : M} (hf : Maps f X Y) (hp : Image f S T) : Sub T Y := by
  intro y hy
  obtain ⟨x,_,hxy⟩ := (hp y).1 hy
  exact hf.2 x y (hf.1.domain hxy) hxy

theorem Small.mono (h : Small q τ B) (zf : ZF M) (hq : Maps q c Y)
    (hτ : FullLaw w Y τ) (sub : Sub A B) : Small q τ A := by
  obtain ⟨b,hb,nb⟩ := h
  obtain ⟨a,ha⟩ := zf.image hq A
  refine ⟨a,ha,hτ.sub_null zf ?_ (Image.subset hq hb) nb⟩
  intro y hy
  obtain ⟨x,hx,hxy⟩ := (ha y).1 hy
  exact (hb y).2 ⟨x,sub x hx,hxy⟩

theorem FullProbability.nonNull (h : FullProbability w Y τ) (zf : ZF M) (hw : Omega w) :
    ¬ Null τ Y := by
  obtain ⟨a,ha,oa⟩ := h.2
  rintro ⟨b,hb,eb⟩
  obtain rfl := (h.1.graph Y (.refl Y)).unique ha hb
  obtain ⟨r,hr⟩ := zf.one_member hw oa
  exact eb r hr

theorem BorelProbability.outside (h : BorelProbability w c coin) (zf : ZF M)
    (hw : Omega w) {E : M} (hE : Null coin E) : ∃ r, r ∈ᵐ c ∧ ¬ r ∈ᵐ E := by
  obtain ⟨⟨D,hD,hμ⟩,o,hc,ho⟩ := h
  obtain ⟨a,ha,ea⟩ := hE
  by_contra no
  have hce : Sub c E := fun x hx => Classical.byContradiction fun hn => no ⟨x,hx,hn⟩
  obtain rfl := zf.extSub hce (hD.1.2.1 E (hμ.2.1.domain ha))
  obtain rfl := hμ.2.1.unique hc ha
  obtain ⟨r,hr⟩ := zf.one_member hw ho
  exact ea r hr

theorem RawZero.fresh (h : RawZero w c coin q τ) (zf : ZF M) (hw : Omega w)
    (hf : Fair w c coin) {T : M} (hT : Test w c coin T) :
    ∃ r A, r ∈ᵐ c ∧ SectionSet c T r A ∧ Small q τ A := by
  obtain ⟨E,hE,he⟩ := h T hT
  obtain ⟨r,hr,hre⟩ := hf.1.outside zf hw hE
  obtain ⟨A,hA,hs⟩ := he r hr hre
  exact ⟨r,A,hr,hA,hs⟩

end IU844
