import IU11121Hull

/-! Transfer of the definitional extensions of the pinned ZFC language. -/
open IU16410
namespace IU11121.Hull
universe u
variable (M : Sets.{u})

theorem sub (a b : E M) : (small M).sub a b ↔ M.sub a.val b.val := by
  refine ⟨?_,fun h x => h x.val⟩
  intro h x hx
  by_contra hn
  obtain ⟨z,hz⟩ := wit3 M .subset a b b ⟨x,hx,hn⟩
  exact hz.2 (h z hz.1)

theorem trans (a : E M) : (small M).isTrans a ↔ M.isTrans a.val := by
  refine ⟨?_,fun h x hx => (sub M x a).mpr (h _ hx)⟩
  intro h x hx
  by_contra hn
  obtain ⟨z,hz⟩ := wit3 M .trans a a a ⟨x,hx,hn⟩
  exact hz.2 ((sub M z a).mp (h z hz.1))

theorem ord (a : E M) : (small M).Ordinal a ↔ M.Ordinal a.val := by
  constructor
  · rintro ⟨t,u,l⟩
    refine ⟨(trans M a).mp t,?_,?_⟩
    · intro x hx
      by_contra hn
      obtain ⟨z,hz⟩ := wit3 M .hereditary a a a ⟨x,hx,hn⟩
      exact hz.2 ((trans M z).mp (u z hz.1))
    · intro x y hx hy
      by_contra hn
      obtain ⟨z,hz⟩ := wit3 M .linear a a a ⟨x,hx,y,hy,hn⟩
      obtain ⟨w,hw⟩ := wit3 M .linear' a z a hz.2
      exact hw.2 ((l z w hz.1 hw.1).imp_left (congrArg Subtype.val))
  · rintro ⟨t,u,l⟩
    exact ⟨(trans M a).mpr t,fun x hx => (trans M x).mpr (u _ hx),
      fun x y hx hy => (l x.val y.val hx hy).imp_left Subtype.ext⟩

theorem map (f a b : E M) : (small M).Map f a b ↔ M.Map f.val a.val b.val := by
  constructor
  · rintro ⟨g,i⟩
    constructor
    · intro t ht
      by_contra hn
      obtain ⟨z,hz⟩ := wit3 M .graph f a b ⟨t,ht,hn⟩
      obtain ⟨x,hx,eq⟩ := g z hz.1
      exact hz.2 ⟨x.val,hx,congrArg Subtype.val eq⟩
    · intro x hx
      by_contra hn
      obtain ⟨z,hz⟩ := wit3 M .image f a b ⟨x,hx,hn⟩
      exact hz.2 (i z hz.1)
  · rintro ⟨g,i⟩
    refine ⟨?_,fun x hx => i _ hx⟩
    intro t ht
    obtain ⟨z,hz⟩ := wit3 M .entry f a t (g _ ht)
    exact ⟨z,hz.1,Subtype.ext hz.2⟩

theorem inj (f a : E M) : (small M).InjOn f a ↔ M.InjOn f.val a.val := by
  refine ⟨?_,fun x y z hy hz eq => Subtype.ext (x _ _ hy hz (congrArg Subtype.val eq))⟩
  intro h x y hx hy eq
  by_contra hn
  obtain ⟨z,hz⟩ := wit3 M .inj f a a ⟨x,hx,y,hy,eq,hn⟩
  obtain ⟨w,hw⟩ := wit3 M .inj' f a z hz.2
  exact hw.2.2 (congrArg Subtype.val (h z w hz.1 hw.1 (Subtype.ext hw.2.1)))

theorem onto (f a b : E M) : (small M).Onto f a b ↔ M.Onto f.val a.val b.val := by
  constructor
  · intro h y hy
    by_contra hn
    obtain ⟨z,hz⟩ := wit3 M .missing f a b ⟨y,hy,hn⟩
    obtain ⟨w,hw,e⟩ := h z hz.1
    exact hz.2 ⟨w.val,hw,congrArg Subtype.val e⟩
  · intro h y hy
    obtain ⟨z,hz⟩ := wit3 M .preimage f a y (h _ hy)
    exact ⟨z,hz.1,Subtype.ext hz.2⟩

theorem equinum (a b : E M) : (small M).Equinum a b ↔ M.Equinum a.val b.val := by
  constructor
  · rintro ⟨f,m,i,o⟩
    exact ⟨f.val,(map M f a b).mp m,(inj M f a).mp i,(onto M f a b).mp o⟩
  · intro h
    obtain ⟨z,hz⟩ := wit3 M .equinum a b a h
    exact ⟨z,(map M z a b).mpr hz.1,(inj M z a).mpr hz.2.1,(onto M z a b).mpr hz.2.2⟩

theorem card (a : E M) : (small M).Card a ↔ M.Card a.val := by
  refine ⟨fun h => ⟨(ord M a).mp h.1,?_⟩,
    fun h => ⟨(ord M a).mpr h.1,fun b hb e => h.2 _ hb ((equinum M b a).mp e)⟩⟩
  intro b hb eq
  obtain ⟨z,hz⟩ := wit3 M .smaller a a a ⟨b,hb,eq⟩
  exact h.2 z hz.1 ((equinum M z a).mpr hz.2)

theorem infcard (a : E M) : (small M).InfiniteCard a ↔ M.InfiniteCard a.val :=
  and_congr (card M a) (or_congr ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩ Iff.rfl)

theorem next (a b : E M) (h : M.Next a.val b.val) : (small M).Next a b :=
  ⟨(card M b).mpr h.1,h.2.1,fun c hc e =>
    (h.2.2 c.val ((card M c).mp hc) e).imp_left Subtype.ext⟩

theorem high (laws : M.ZFC) :
    (small M).IsAleph (small M).omegaOne (small M).K := by
  obtain ⟨f,hf⟩ := wit3 M .aleph (zero M) (zero M) (zero M) laws.K_spec.2
  refine ⟨(infcard M _).mpr laws.K_spec.1,f,(map M f _ _).mpr hf.1,
    fun i j => hf.2.1 i.val j.val,?_⟩
  intro c
  constructor
  · rintro ⟨h,hc⟩
    obtain ⟨i,hi⟩ := wit3 M .preimage f (small M).omegaOne c
      ((hf.2.2 _).mp ⟨h,(infcard M c).mp hc⟩)
    exact ⟨i,hi.1,Subtype.ext hi.2⟩
  · rintro ⟨i,hi,e⟩
    have h := (hf.2.2 _).mpr ⟨i.val,hi,congrArg Subtype.val e⟩
    exact ⟨h.1,(infcard M c).mpr h.2⟩

end IU11121.Hull
