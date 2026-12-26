import IU822FairRegular
import IU822FairGraph

namespace IU822Internal.Fair
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code Budget MeasureLimits CodeChoice 
noncomputable section
universe u
variable {M : Type u} [L.Structure M]


variable {h : M ⊨ zf}

/-- Disjoint additivity at the level of strict cuts. For the lower bound,
compact cores of the two summands have disjoint clopen neighborhoods
inside any given open cover of their union. -/
theorem FiniteContent.split (hc : FiniteContent h) {X Y U : M} (hx : regular X)
    (hy : regular Y) (hu : union2 X Y U) (hd : ∀ r, mem r X → ¬mem r Y) (t : Q h) :
    below U t ↔ ∃ a b : Q h, (a = 0 ∨ below X a) ∧ (b = 0 ∨ below Y b) ∧ t < a + b := by
  constructor
  · intro hb
    obtain ⟨q,hlt,hq⟩ := below_iff.mp hb
    obtain ⟨e,he,hte⟩ := Q.gap hlt
    obtain ⟨a,ha,hax⟩ := low_threshold hx.1 he
    obtain ⟨b,hb,hby⟩ := low_threshold hy.1 he
    refine ⟨a,b,ha,hb,Q.not_le.mp ?_⟩
    intro hab
    apply hq
    refine (hc.add_cover hax hby (S := U) (fun r => (hu r).mp)).increase ?_
    rw [show a+e+(b+e) = a+b+e+e by ac_rfl]
    exact le_trans (Q.add_le_add (Q.add_le_add hab le_rfl) le_rfl) hte.le
  · rintro ⟨a,b,ha,hb,ht⟩
    obtain ⟨K,hK,hkx,hak⟩ := hc.inner_bound hx ha
    obtain ⟨L,hL,hly,hbl⟩ := hc.inner_bound hy hb
    obtain ⟨e,he,he'⟩ := gap_one ht
    apply below_witness (y := t+e) (by simpa using (Q.add_lt_add_iff_left t).mpr he)
    rintro ⟨O,hO,hs,hcap⟩
    obtain ⟨_,P,hP,hkp,hpo,hpl⟩ := compact_excluding h hK hL hO
      (fun r hr => hs r ((hu r).mpr (.inl (hkx r hr))))
      (fun r hr hr' => hd r (hkx r hr) (hly r hr'))
    obtain ⟨_,R,hR,hlr,hro,hrp⟩ := compact_excluding h hL hP.2.1 hO
      (fun r hr => hs r ((hu r).mpr (.inr (hly r hr))))
      (fun r hr hr' => hpl r hr' hr)
    obtain ⟨_,Z,_,_,hZ,hz⟩ := hP.union h hR
    obtain ⟨p,hp⟩ := hc.exists_wt hP
    obtain ⟨s,hs'⟩ := hc.exists_wt hR
    obtain ⟨z,hz'⟩ := hc.exists_wt hZ
    have hzo : sub Z O := fun r hr => ((hz r).mp hr).elim (hpo r) (hro r)
    have hsum := (hc.join_wt hp hs' hz' (fun r hr hr' => hrp r hr' hr) hz).1
    exact (not_lt_of_ge (le_trans (Q.add_le_add (hak P p hp hkp) (hbl R s hs' hlr))
      (le_trans hsum (cap_iff.mp (show capQ O (t+e) from hcap) Z z hz' hzo)))) he'

/-- Continuity from below. A closed core is covered by an internally
finite initial segment of the chosen open approximations. The same error
set works for every member of this segment. -/
theorem FiniteContent.limit (hc : FiniteContent h) (had : internalAD M)
    {F D U : M} (hf : sequenceIn F D) (hb : ∀ i X, nat i → app F i X → borel X)
    (hu : unionOf F U) (t : Q h) (ht : below U t) :
    ∃ i X, nat i ∧ initPart F i X ∧ below X t := by
  have hr : ∀ i X, nat i → app F i X → regular X :=
    fun i X hi ha => regular_borel h had hc (hb i X hi ha)
  obtain ⟨K,hK,hku,hkt⟩ := hc.inner (Regularity.countable_union h had hc hf hr hu) ht
  obtain ⟨y,ty,hn⟩ := below_iff.mp hkt
  obtain ⟨e,he,he'⟩ := Q.gap ty
  obtain ⟨G,_,E,hg,heo,hce,hgo,heq⟩ :=
    ad_open_error h had hc.union hc.empty hf hr he
  have hcover : ∀ r, mem r K → inUnion G r := by
    intro r hrk
    obtain ⟨i,X,hi,hx,hrx⟩ := (hu r).mp (hku r hrk)
    obtain ⟨W,hw⟩ := MeasureLimits.read hg hi
    exact ⟨i,W,hi,hw,(heq i X W hi hx hw).1 r hrx⟩
  obtain ⟨n,hN,hnG⟩ := compact h hK hg (fun i W hi => hgo i hi W) hcover
  obtain ⟨X,hX,_⟩ := init_borel h hf hb n hN
  refine ⟨n,X,hN,hX,below_witness (y := t+e)
    (by simpa using (Q.add_lt_add_iff_left t).mpr he) ?_⟩
  intro hxe
  have hee : coverQ E e := ⟨E,heo,fun _ hh => hh,hce⟩
  apply hn
  refine (hc.add_cover hxe hee (S := K) ?_).increase he'.le
  intro r hrk
  obtain ⟨i,W,hin,hw,hrw⟩ := hnG r hrk
  have hi := hN.mem_nat h i hin
  obtain ⟨Y,hy⟩ := MeasureLimits.read hf hi
  by_cases hry : mem r Y
  · exact .inl ((hX r).mpr ⟨i,Y,hin,hy,hry⟩)
  · exact .inr ((heq i Y W hi hy hw).2 r hrw hry)

theorem FiniteContent.zero_value (hc : FiniteContent h) {o : M} (ho : zero o) :
    coinValue o o := by
  intro p
  refine ⟨fun hp => (ho p hp).elim,?_⟩
  rintro ⟨a,b,_,hf,hs⟩
  have ht : below o (ratOf h hf) := hs
  exact (ht.not_cover ⟨o,empty_open ho,fun _ hh => hh,
    (hc.empty o ho).increase (ratOf h hf).nonneg⟩).elim

end
end IU822Internal.Fair
