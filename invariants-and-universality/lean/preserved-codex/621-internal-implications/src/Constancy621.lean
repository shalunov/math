import Basis621
open IU16410
namespace IU621
universe u
variable {M : Sets.{u}} {F x q f R k E S : M.obj}

theorem ZF.emptyFlip (h : ZF M) (hx : M.mem x (Cantor M)) : Flip M M.empty x x := by
  intro i
  simp only [h.empty i,iff_false]
  exact ⟨fun e => ⟨(h.power _ _).mp hx _ e,fun n => n e⟩,fun e => Classical.byContradiction e.2⟩

theorem ZF.sectionSequence (h : ZF M) [iu : IU611.ZF M] (cf : Cover M (Cantor M) F) :
    ∃ x t, M.mem x (Cantor M) ∧ DenseSequence M t ∧
      ∀ y, M.mem y (Cantor M) → Meets M t y → ∀ i, M.mem i M.omega →
        ¬ M.atPair (M.app F i) x y ∧ ¬ M.atPair (M.app F i) y x := by
  obtain ⟨G,cg,ev⟩ := h.twinCover cf M.empty
  obtain ⟨x,hx,sec⟩ := h.sectionPoint cg
  let R := fun i u => ∃ W, M.atPair G i W ∧
    ∀ y, M.mem y u ↔ M.mem y (Cantor M) ∧ InsideBox M W x y
  have dr : D2 M R := by
    intro C i u hi hu
    unfold R
    apply Ctx.ex
    refine Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift hi) C.head) ?_
    apply Ctx.all
    exact Ctx.iff (Ctx.mem C.next.head (Ctx.lift (Ctx.lift hu)))
      (Ctx.conj (Ctx.mem C.next.head (Ctx.const _ _))
        (h.insideDef _ _ _ _ (Ctx.lift C.head) (Ctx.const _ _) C.next.head))
  obtain ⟨t,mt,rule⟩ := h.graph M.omega (M.power (Cantor M)) dr (by
    intro i hi
    obtain ⟨u,defn⟩ := h.sep (Cantor M) (P := InsideBox M (M.app G i) x)
      (fun C _ hy => h.insideDef _ _ _ _ (C.const _) (C.const _) hy)
    refine ⟨u,(h.power _ _).mpr (fun _ e => ((defn _).mp e).1),⟨_,(cg.1.2 _ hi).2,defn⟩,?_⟩
    rintro v _ ⟨W,e,p⟩
    rw [← (h.map_eval cg.1 e).2] at p
    exact h.ext _ _ (fun y => (p y).trans (defn y).symm))
  have spec (i) (hi : M.mem i M.omega) (y) : M.mem y (M.app t i) ↔
      M.mem y (Cantor M) ∧ InsideBox M (M.app G i) x y := by
    obtain ⟨_,e,p⟩ := rule _ hi
    rw [(h.map_eval cg.1 e).2]
    exact p y
  refine ⟨x,t,hx,⟨mt,?_⟩,?_⟩
  · intro i hi
    refine ⟨fun _ e => ((spec i hi _).mp e).1,?_,?_⟩
    · intro y hy
      obtain ⟨_,m,hm,free⟩ := (spec i hi y).mp hy
      exact ⟨m,hm,fun _ hz yz => (spec i hi _).mpr ⟨hz,m,hm,
        fun _ _ a b l r => free _ _ a b l (yz.chain r)⟩⟩
    · intro y hy n hn
      obtain ⟨z,hz,yz,d⟩ := sec i hi y n hy hn
      exact ⟨z,(spec i hi _).mpr ⟨hz,d⟩,yz⟩
  · intro y hy meet i hi
    obtain ⟨_,_,_,clear⟩ := (spec i hi y).mp (meet i hi)
    have no : ¬ TwinTest M M.empty F i x y := fun p =>
      clear _ _ hx hy (nearSelf _ _ _) (nearSelf _ _ _) ((ev i hi x y hx hy).mpr p)
    exact ⟨fun e => no ⟨_,(cf.1.2 i hi).2,.inl e⟩,
      fun e => no ⟨_,(cf.1.2 i hi).2,.inr ⟨y,x,h.emptyFlip hy,h.emptyFlip hx,e⟩⟩⟩

theorem lexDef (M : Sets.{u}) (k : M.obj) : D2 M (IU611.Lex M k) := by
  intro C a b ha hb
  unfold IU611.Lex
  apply Ctx.ex
  refine Ctx.conj (Ctx.mem C.head (Ctx.const _ _))
    (Ctx.conj (Ctx.mem C.head (Ctx.lift ha)) (Ctx.conj (Ctx.neg (Ctx.mem C.head (Ctx.lift hb))) ?_))
  apply Ctx.all
  exact Ctx.imp (Ctx.mem C.next.head (Ctx.lift C.head))
    (Ctx.iff (Ctx.mem C.next.head (Ctx.lift (Ctx.lift ha)))
      (Ctx.mem C.next.head (Ctx.lift (Ctx.lift hb))))

theorem ZF.rival (h : ZF M) (mf : M.Map f (Cantor M) (M.power k)) :
    ∃ R, ∀ x y, M.mem x (Cantor M) → M.mem y (Cantor M) →
      (M.atPair R x y ↔ IU611.Lex M k (M.app f x) (M.app f y)) := by
  let D := fun (_ x y : M.obj) => ∃ a b, M.atPair f x a ∧ M.atPair f y b ∧ IU611.Lex M k a b
  have d : D3 M D := by
    intro C _ x y _ hx hy
    unfold D
    apply Ctx.ex
    apply Ctx.ex
    have a := Ctx.lift C.head
    have b := C.next.head
    exact Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift (Ctx.lift hx)) a)
      (Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift (Ctx.lift hy)) b)
        (lexDef M k _ _ _ a b))
  obtain ⟨F,_,ev⟩ := h.relations M.omega (Cantor M) d
  refine ⟨M.app F M.empty,?_⟩
  intro x y hx hy
  refine (ev _ h.zero x y hx hy).trans ⟨?_,
    fun e => ⟨_,_,(mf.2 x hx).2,(mf.2 y hy).2,e⟩⟩
  rintro ⟨_,_,xa,yb,e⟩
  rw [(h.map_eval mf xa).2,(h.map_eval mf yb).2]
  exact e

section
variable [iu : IU611.ZF M]

/-- Derive ordered constancy using the Baire property only on C²,
with no bound on the size of the ordinal. -/
theorem orderedOfBP (Q : QuotientZero M q)
    (bp : ∀ R, BP M (Cantor M) R) : Ordered M q := by
  have h := from611 M
  intro k ok f mf
  obtain ⟨p,mp,_,orbit,ker⟩ := h.projZero Q
  obtain ⟨g,mg,ev⟩ := h.comp mp mf
  obtain ⟨R,spec⟩ := h.rival mg
  have inv (x y) (hx : M.mem x (Cantor M)) (hy : M.mem y (Cantor M)) (e : EZero M x y) :
      M.app g x = M.app g y := by
    rw [ev _ hx,ev _ hy,(ker _ _ hx hy).mpr e]
  have thin : Thin M (Cantor M) R := by
    apply h.asymThin (bp R)
    intro a b c d ha hb hc hd bc ad
    rw [spec _ _ ha hb,spec _ _ hc hd,← inv _ _ hb hc bc,← inv _ _ ha hd ad]
    exact IU611.asymmetric ok
  obtain ⟨F,cf,cover⟩ := thin
  obtain ⟨x,t,hx,dt,free⟩ := h.sectionSequence cf
  refine ⟨_,t,(mg.2 _ hx).1,dt,?_⟩
  rintro a ⟨y,hy,meet,ey⟩
  have e := ((orbit y hy).same ey h hy).mpr (EZero.refl h y)
  rw [← e,← ev _ hy]
  apply Classical.byContradiction
  intro ne
  rcases IU611.compareLex ok ((h.power _ _).mp (mg.2 _ hy).1)
      ((h.power _ _).mp (mg.2 _ hx).1) ne with l|r
  · obtain ⟨i,hi,e⟩ := cover _ _ hy hx ((spec _ _ hy hx).mpr l)
    exact (free _ hy meet i hi).2 e
  · obtain ⟨i,hi,e⟩ := cover _ _ hx hy ((spec _ _ hx hy).mpr r)
    exact (free _ hy meet i hi).1 e

theorem Ordered.ordinalReadout (o : Ordered M q) (h : ZF M) (Q : QuotientZero M q)
    (i) (hi : M.Ordinal i) : Readout M q i := by
  intro f mf
  have mf' : M.Map f q (M.power i) :=
    ⟨mf.1,fun x hx => ⟨(h.power _ _).mpr (hi.1 _ (mf.2 _ hx).1),(mf.2 _ hx).2⟩⟩
  obtain ⟨v,t,_,dt,ev⟩ := o i hi f mf'
  obtain ⟨a,_,ga,_⟩ := h.singleBaire.classes h dt dt
  exact ⟨v,t,ev _ ga ▸ (mf.2 _ (ga.mem Q)).1,dt,ev⟩

/-- Printed (1) ⇒ (2), via the generic value of just the least tag and
then of the unique selected row's classifier. -/
theorem Rows.omitBP (hr : Rows M k E) (Q : QuotientZero M q) (hs : Family M k E S)
    (bp : ∀ R, BP M (Cantor M) R)
    (one : Classifiable M k E) : ¬ M.AtMost q S := by
  have h := from611 M
  have o := orderedOfBP Q bp
  exact hr.omit h hs Q ⟨o.ordinalReadout h Q,o _ h.omegaOrd,h.singleBaire⟩ one

end
end IU621
