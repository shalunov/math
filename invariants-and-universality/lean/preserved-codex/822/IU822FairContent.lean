import IU822FairGrid

namespace IU822Internal.Fair
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code Budget MeasureLimits CodeChoice 
noncomputable section
universe u
variable {M : Type u} [L.Structure M]


/-- Properties of the finite tree weights used by the extension argument.
These apply only to internally coded clopens. -/
structure FiniteContent (h : M ⊨ zf) : Prop where
  exists_wt : ∀ {q C : M}, banCode q C → ∃ x : Q h, wt C x
  empty_wt : ∀ {o : M}, zero o → wt o (0 : Q h)
  join_wt : ∀ {X Y Z : M} {x y z : Q h}, wt X x → wt Y y → wt Z z →
    (∀ r, mem r X → ¬mem r Y) → union2 X Y Z → (x+y ≤ z ∧ z ≤ x+y)

variable {h : M ⊨ zf}

theorem FiniteContent.monotone (hc : FiniteContent h) {A B : M} {x y : Q h}
    (ha : wt A x) (hb : wt B y) (hs : sub A B) : x ≤ y := by
  obtain ⟨_,hA⟩ := ha.coded
  obtain ⟨_,hB⟩ := hb.coded
  obtain ⟨_,D,_,_,hD,hd⟩ := hB.diff h hA
  obtain ⟨d,hd'⟩ := hc.exists_wt hD
  have he : union2 A D B := by
    intro r
    exact ⟨fun hr => or_iff_not_imp_left.mpr (fun hn => (hd r).mpr ⟨hr,hn⟩),
      fun hr => hr.elim (hs r) (fun h' => ((hd r).mp h').1)⟩
  have hxy := (hc.join_wt ha hd' hb (fun r hr hm => ((hd r).mp hm).2 hr) he).1
  exact le_trans (by simpa using Q.add_le_add (le_refl x) d.nonneg) hxy

theorem FiniteContent.cap_wt (hc : FiniteContent h) {B : M} {x : Q h}
    (hb : wt B x) : capQ B x :=
  cap_iff.mpr fun _ _ ha hs => hc.monotone ha hb hs

theorem FiniteContent.empty (hc : FiniteContent h) (o : M) (ho : zero o) :
    capQ o (0 : Q h) := hc.cap_wt (hc.empty_wt ho)

theorem FiniteContent.union (hc : FiniteContent h) (U V W : M)
    (hu : openCantor U) (hv : openCantor V) (hw : union2 U V W) (x y : Q h)
    (hx : capQ U x) (hy : capQ V y) : capQ W (x+y) := by
  apply cap_iff.mpr
  intro C z hz hs
  obtain ⟨_,hC⟩ := hz.coded
  obtain ⟨_,A,_,B,_,ha,_,hb,hau,hbv,hd,he⟩ :=
    partition h hC hu hv (fun r hr => (hw r).mp (hs r hr))
  obtain ⟨a,ha'⟩ := hc.exists_wt ha
  obtain ⟨b,hb'⟩ := hc.exists_wt hb
  exact le_trans (hc.join_wt ha' hb' hz hd he).2
    (Q.add_le_add (cap_iff.mp hx A a ha' hau) (cap_iff.mp hy B b hb' hbv))

theorem FiniteContent.add_cover (hc : FiniteContent h) {X Y S : M} {x y : Q h}
    (hx : coverQ X x) (hy : coverQ Y y) (hs : ∀ r, mem r S → mem r X ∨ mem r Y) :
    coverQ S (x+y) := by
  obtain ⟨U,hu,hxu,hcx⟩ := hx
  obtain ⟨V,hv,hyv,hcy⟩ := hy
  obtain ⟨W,hw⟩ := zf_binaryUnion h U V
  exact ⟨W,open_union hu hv hw,
    fun r hr => (hw r).mpr ((hs r hr).imp (hxu r) (hyv r)),hc.union U V W hu hv hw x y hcx hcy⟩

theorem FiniteContent.approx_open (hc : FiniteContent h) {U : M} (hu : openCantor U)
    {e : Q h} (he : 0 < e) :
    ∃ C q E, banCode q C ∧ sub C U ∧ openCantor E ∧ capQ E e ∧
      ∀ r, mem r E ↔ mem r U ∧ ¬mem r C := by
  obtain ⟨t,ht,hcap⟩ := cap_grid U he
  have hex : ∃ C, ∃ x : Q h, wt C x ∧ sub C U ∧ t ≤ x := by
    rcases ht with rfl | ⟨C,x,hx,hs,hlt⟩
    · obtain ⟨o,ho⟩ := zf_empty h
      exact ⟨o,0,hc.empty_wt ho,fun r hr => (ho r hr).elim,le_rfl⟩
    · exact ⟨C,x,hx,hs,hlt.le⟩
  obtain ⟨C,x,hx,hs,htx⟩ := hex
  obtain ⟨q,hC⟩ := hx.coded
  obtain ⟨E,_,hE⟩ := borel_diff h (hu.borel h) (hC.1.borel h)
  refine ⟨C,q,E,hC,hs,hu.diff h hC.2.1 hE,cap_iff.mpr ?_,hE⟩
  intro B y hy hb
  obtain ⟨_,hB⟩ := hy.coded
  obtain ⟨_,Z,_,_,hZ,hz⟩ := hC.union h hB
  obtain ⟨z,hz'⟩ := hc.exists_wt hZ
  have hzu : sub Z U := fun r hr => ((hz r).mp hr).elim (hs r)
    (fun hr' => ((hE r).mp (hb r hr')).1)
  have hd : ∀ r, mem r C → ¬mem r B :=
    fun r hr hr' => ((hE r).mp (hb r hr')).2 hr
  exact (Q.add_le_add_iff_left t).mp (le_trans (Q.add_le_add htx le_rfl)
    (le_trans (hc.join_wt hx hy hz' hd hz).1 (cap_iff.mp hcap Z z hz' hzu)))

theorem below_witness {X : M} {a y : Q h} (hy : a < y) (hn : ¬coverQ X y) :
    below X a := below_iff.mpr ⟨y,hy,hn⟩

theorem gap_one {a b : Q h} (hab : a < b) : ∃ e : Q h, 0 < e ∧ a+e < b := by
  obtain ⟨e,he,he'⟩ := Q.gap hab
  exact ⟨e,he,lt_of_le_of_lt (by simpa using Q.add_le_add (le_refl (a+e)) e.nonneg) he'⟩

theorem FiniteContent.wt_below (hc : FiniteContent h) {C : M} {x : Q h}
    (hw : wt C x) (t : Q h) : below C t ↔ t < x := by
  obtain ⟨_,hC⟩ := hw.coded
  constructor
  · intro hb
    exact Q.not_le.mp fun hle =>
      hb.not_cover ⟨C,hC.1,fun _ hh => hh,(hc.cap_wt hw).increase hle⟩
  · intro hlt
    obtain ⟨e,he,ht⟩ := gap_one hlt
    have hte : t < t+e := by simpa using (Q.add_lt_add_iff_left t).mpr he
    apply below_witness hte
    rintro ⟨_,_,hs,hcap⟩
    exact (not_lt_of_ge (cap_iff.mp (show capQ _ (t+e) from hcap) C x hw hs)) ht

theorem regular.get {X : M} (hx : regular X) {e : Q h} (he : 0 < e) :
    ∃ U V T, separates X U V ∧ meet2 U V T ∧ capQ T e := by
  obtain ⟨U,V,hsep,T,hmeet,hc⟩ := hx.2 _ _ e.frac (Num.nz ((Q.pos_iff e).mp he))
  exact ⟨U,V,T,hsep,hmeet,hc⟩

theorem FiniteContent.inner (hc : FiniteContent h) {X : M} {a : Q h}
    (hx : regular X) (hb : below X a) :
    ∃ K, closedCantor K ∧ sub K X ∧ below K a := by
  obtain ⟨y,hay,hy⟩ := below_iff.mp hb
  obtain ⟨e,he,he'⟩ := Q.gap hay
  obtain ⟨U,V,T,⟨hu,hv,hxu,hxv⟩,ht,hcap⟩ := hx.get he
  obtain ⟨K,hk,hK⟩ := complement_closed h hv
  have hsub : sub K X := by
    intro r hr
    obtain ⟨hbr,hnv⟩ := (hk r).mp hr
    exact Classical.byContradiction fun hn => hnv (hxv r hbr hn)
  refine ⟨K,hK,hsub,below_witness (y := a+e)
    (by simpa using (Q.add_lt_add_iff_left a).mpr he) ?_⟩
  intro hke
  obtain ⟨T',ht',hT'⟩ := open_inter h hu hv
  have et := zf_extensionality h T' T (fun r => (hT' r).trans (ht r).symm)
  subst T'
  have hte : coverQ T e := ⟨T,ht',fun _ hh => hh,hcap⟩
  apply hy
  refine (hc.add_cover hke hte (S := X) ?_).increase he'.le
  intro r hr
  by_cases hrv : mem r V
  · exact .inr ((ht r).mpr ⟨hxu r hr,hrv⟩)
  · exact .inl ((hk r).mpr ⟨hx.1 r hr,hrv⟩)

theorem FiniteContent.inner_bound (hc : FiniteContent h) {X : M} {a : Q h}
    (hx : regular X) (ha : a = 0 ∨ below X a) :
    ∃ K, closedCantor K ∧ sub K X ∧
      ∀ P, ∀ p : Q h, wt P p → sub K P → a ≤ p := by
  rcases ha with rfl|hb
  · obtain ⟨o,ho⟩ := zf_empty h
    exact ⟨o,(zf_ban_empty h ho).2.1,fun r hr => (ho r hr).elim,fun _ p _ _ => p.nonneg⟩
  obtain ⟨K,hK,hsub,hb'⟩ := hc.inner hx hb
  exact ⟨K,hK,hsub,fun P p hp hs => ((hc.wt_below hp a).mp (hb'.mono hs)).le⟩

theorem compact_excluding (h : M ⊨ zf) {K L O : M} (hK : closedCantor K) (hL : closedCantor L)
    (ho : openCantor O) (hs : sub K O) (hd : ∀ r, mem r K → ¬mem r L) :
    ∃ p P, banCode p P ∧ sub K P ∧ sub P O ∧ ∀ r, mem r P → ¬mem r L := by
  obtain ⟨V,hv,hV⟩ := complement_open h hL
  obtain ⟨U,hu,he⟩ := open_inter h ho hV
  obtain ⟨p,P,_,hp,hkp,hpu⟩ := separate h hK hu (fun r hr => (he r).mpr
    ⟨hs r hr,(hv r).mpr ⟨hK.1 r hr,hd r hr⟩⟩)
  exact ⟨p,P,hp,hkp,fun r hr => ((he r).mp (hpu r hr)).1,
    fun r hr => ((hv r).mp ((he r).mp (hpu r hr)).2).2⟩

end
end IU822Internal.Fair
