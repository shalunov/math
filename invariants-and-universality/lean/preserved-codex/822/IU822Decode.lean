import IU822Existence

namespace IU822Internal
open FirstOrder FirstOrder.Language Code
universe u
variable {M : Type u} [L.Structure M]

theorem bit.eq (h : M ⊨ zf) {a b : M} (ha : bit a) (hb : bit b)
    (h0 : zero a ↔ zero b) : a = b := by
  rcases ha with a0 | ⟨u,hu,ua⟩
  · exact zf_zero_unique h a0 (h0.mp a0)
  rcases hb with b0 | ⟨v,hv,vb⟩
  · exact zf_zero_unique h (h0.mpr b0) b0
  have eq := zf_zero_unique h hu hv
  subst v
  exact zf_succ_unique h ua vb

theorem binary.baire (h : M ⊨ zf) {x : M} (hx : binary x) : baire x := by
  obtain ⟨w,t,hw,ht,hg⟩ := hx
  refine ⟨w,hw,?_,hg.2⟩
  intro p hp
  obtain ⟨i,b,hi,hb,hp⟩ := hg.1 p hp
  exact ⟨i,b,hi,Oracle.bit_mem_omega h hw ((ht b).mp hb),hp⟩

theorem bitRead_total (h : M ⊨ zf) {z i : M} (hz : baire z) (hi : nat i) :
    ∃! b, bitRead z i b := by
  obtain ⟨w,hw,hg⟩ := hz
  obtain ⟨a,ha,_⟩ := hg.2 i ((hw.mem_iff i).mpr hi)
  obtain ⟨e,he⟩ := zf_empty h
  obtain ⟨u,hu⟩ := zf_succ h e
  have choose : ∃ b : M, bit b ∧ (zero b ↔ zero a) := by
    by_cases h0 : zero a
    · exact ⟨e,Or.inl he,⟨fun _ => h0,fun _ => he⟩⟩
    · exact ⟨u,Or.inr ⟨e,he,hu⟩,⟨fun he' =>
        (he' e ((hu e).mpr (Or.inr rfl))).elim, fun hz' => (h0 hz').elim⟩⟩
  obtain ⟨b,hb,hba⟩ := choose
  refine ⟨b,⟨hi,hb,a,ha,hba⟩,?_⟩
  rintro c ⟨_,hc,d,hd,hcd⟩
  have eq := app_unique hg ha hd
  subst d
  exact bit.eq h hc hb (hcd.trans hba.symm)

theorem graph.ext (h : M ⊨ zf) {f g a b c d : M}
    (hf : graph f a b) (hg : graph g c d)
    (e : ∀ i y, app f i y ↔ app g i y) : f = g := by
  refine zf_extensionality h f g fun p => ⟨?_,?_⟩
  · intro hp
    obtain ⟨i,y,_,_,hi⟩ := hf.1 _ hp
    obtain ⟨q,hq,hgq⟩ := (e i y).mp ⟨p,hi,hp⟩
    exact zf_orderedPair_unique h hq hi ▸ hgq
  · intro hp
    obtain ⟨i,y,_,_,hi⟩ := hg.1 _ hp
    obtain ⟨q,hq,hfq⟩ := (e i y).mpr ⟨p,hi,hp⟩
    exact zf_orderedPair_unique h hq hi ▸ hfq

theorem decode.unique (h : M ⊨ zf) {z x y : M} (hx : decode z x) (hy : decode z y) :
    x = y := by
  obtain ⟨_,_,_,_,gx⟩ := hx.1
  obtain ⟨_,_,_,_,gy⟩ := hy.1
  exact graph.ext h gx gy (fun i b => (hx.2 i b).trans (hy.2 i b).symm)

/-- The arbitrary natural play is read bitwise. Zero codes zero and all other
numbers code one. This makes every natural play legal, even in a nonstandard model. -/
theorem zf_decode (h : M ⊨ zf) {z : M} (hz : baire z) : ∃! x, decode z x := by
  obtain ⟨w,hw⟩ := zf_omega h
  obtain ⟨t,ht⟩ := zf_isTwo h
  obtain ⟨D,hD⟩ := zf_productBound h w t
  have hdef : (Set.univ : Set M).Definable₁ L
      {p | ∃ i b, orderedPair p i b ∧ bitRead z i b} :=
    parameters (M := M) (n := 1) (k := 1)
      (dex (dex (dand
        (dorderedPair (Sum.inl (Sum.inl (Sum.inr 0 : Fin 1 ⊕ Fin 1))) (Sum.inl (Sum.inr ())) (Sum.inr ()))
        (dbitRead (Sum.inl (Sum.inl (Sum.inl 0 : Fin 1 ⊕ Fin 1))) (Sum.inl (Sum.inr ())) (Sum.inr ()))))) ![z]
  obtain ⟨x,hx⟩ := zf_separation h D hdef
  have eq : ∀ i b, app x i b ↔ bitRead z i b := by
    refine fun i b => ⟨?_,?_⟩
    · rintro ⟨p,hp,hpx⟩
      obtain ⟨j,c,hq,hr⟩ := ((hx p).mp hpx).2
      obtain ⟨rfl,rfl⟩ := orderedPair_inj hp hq
      exact hr
    · intro hr
      obtain ⟨p,hp⟩ := zf_orderedPair h i b
      exact ⟨p,hp,(hx p).mpr ⟨hD p i b ((hw.mem_iff i).mpr hr.1)
        ((ht b).mpr hr.2.1) hp, i,b,hp,hr⟩⟩
  have g : graph x w t := by
    constructor
    · intro p hp
      obtain ⟨i,b,hip,hr⟩ := ((hx p).mp hp).2
      exact ⟨i,b,(hw.mem_iff i).mpr hr.1,(ht b).mpr hr.2.1,hip⟩
    · intro i hi
      exact (existsUnique_congr (eq i)).mpr (bitRead_total h hz ((hw.mem_iff i).mp hi))
  have dec : decode z x := ⟨⟨w,t,hw,ht,g⟩,eq⟩
  exact ⟨x,dec,fun _ hd => decode.unique h hd dec⟩

theorem decode_self (h : M ⊨ zf) {x : M} (hx : binary x) : decode x x := by
  refine ⟨hx, fun i b => ?_⟩
  obtain ⟨w,t,hw,ht,g⟩ := hx
  constructor
  · intro hb
    obtain ⟨hi,hb'⟩ := app_typed g hb
    exact ⟨(hw.mem_iff i).mp hi,(ht b).mp hb',b,hb,Iff.rfl⟩
  · rintro ⟨_,hb,a,ha,h0⟩
    have e := bit.eq h hb ((ht a).mp (app_typed g ha).2) h0
    exact e.symm ▸ ha

theorem sectionWin_iff (h : M ⊨ zf) {z x d : M} (hd : decode z x) (ho : degreeOf d x)
    (A r : M) : sectionWin A r z ↔ row A r d := by
  refine ⟨?_,fun hp => ⟨x,d,hd,ho,hp⟩⟩
  rintro ⟨y,e,hy,he,hr⟩
  have eq := decode.unique h hd hy
  subst y
  exact degreeOf.unique h he ho ▸ hr

end IU822Internal
