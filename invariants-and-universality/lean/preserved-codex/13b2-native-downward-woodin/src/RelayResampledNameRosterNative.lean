import RelayFactorPackNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

def ResampleShape (V : ZFCModel.{0}) (D E A p f P b : V.obj) :=
  SupportMap V P D E ∧
  (∀ x y, V.atPair P x y → ComposedGraph V p x y) ∧
  SupportMap V b D A ∧ ComposedGraph V P f b

private theorem composed_word_ext {p f a b n B : V.obj}
    (am : V.Map a n B) (bm : V.Map b n B)
    (ar : ComposedGraph V p f a) (br : ComposedGraph V p f b) : a = b := by
  apply V.laws.ext
  intro q
  constructor
  · intro qa
    obtain ⟨i,_,rfl⟩ := am.1 _ qa
    exact (br _ _).mpr ((ar _ _).mp qa)
  · intro qb
    obtain ⟨i,_,rfl⟩ := bm.1 _ qb
    exact (ar _ _).mpr ((br _ _).mp qb)

theorem resampleShape_unique
    {D E A p f P Q a b n Base : V.obj}
    (er : SupportStock V n Base E)
    (as : ResampleShape V D E A p f P a) (bs : ResampleShape V D E A p f Q b) :
    a = b := by
  have pm := supportMap_iff.mp as.1
  have qm := supportMap_iff.mp bs.1
  have same : P = Q := model_word_eq_of_eval pm qm (by
    intro x xd
    have l := pm.2 _ xd
    have r := qm.2 _ xd
    exact composed_word_ext (supportMap_iff.mp ((er _).mp l.1))
      (supportMap_iff.mp ((er _).mp r.1)) (as.2.1 _ _ l.2) (bs.2.1 _ _ r.2))
  subst Q
  exact composed_word_ext (supportMap_iff.mp as.2.2.1) (supportMap_iff.mp bs.2.2.1)
    as.2.2.2 bs.2.2.2

/-- The complete resampling of an actual family of names onto a single
original finite support is one internally coded function of its
parameter indices. The canonical source shape selects the same name
whose target evaluation was verified by resample_same_extender_factor. -/
theorem actual_resampled_name_roster
    {n D A Base Len G Proj Names W L X Y S : V.obj}
    (lm : V.Map Len n L) (gg : V.Map G L W) (pj : V.Map Proj n X) (nm : V.Map Names n Y)
    (full : ∀ a, V.mem a S ↔ V.Map a D A)
    (er : ∀ i, V.mem i n → SupportStock V (V.app Len i) Base (V.app G (V.app Len i)))
    (each : ∀ i, V.mem i n → ∃ P a,
      ResampleShape V D (V.app G (V.app Len i)) A (V.app Proj i) (V.app Names i) P a) :
    ∃ F, V.Map F n S ∧
      ∀ i, V.mem i n → ∃ P,
        ResampleShape V D (V.app G (V.app Len i)) A (V.app Proj i) (V.app Names i) P (V.app F i) := by
  obtain ⟨F,r⟩ := V.relate n S (push Len (push G (push Proj (push Names (push D (V.env A))))))
    (fun q => ∃ l E p f P, V.atPair (q 2) (q 0) l ∧ V.atPair (q 3) l E ∧
      V.atPair (q 4) (q 0) p ∧ V.atPair (q 5) (q 0) f ∧
      ResampleShape V (q 6) E (q 7) p f P (q 1))
    (by unfold ResampleShape SupportMap ComposedGraph; sets16410)
  change V.Rel n S F (fun i a => ∃ l E p f P, V.atPair Len i l ∧ V.atPair G l E ∧
    V.atPair Proj i p ∧ V.atPair Names i f ∧ ResampleShape V D E A p f P a) at r
  have shapes (i : V.obj) (hi : V.mem i n) (a : V.obj) :
      (∃ l E p f P, V.atPair Len i l ∧ V.atPair G l E ∧
        V.atPair Proj i p ∧ V.atPair Names i f ∧ ResampleShape V D E A p f P a) ↔
      ∃ P, ResampleShape V D (V.app G (V.app Len i)) A (V.app Proj i) (V.app Names i) P a := by
    constructor
    · rintro ⟨l,E,p,f,P,ll,ge,jp,nf,shape⟩
      have le := map_at lm ll
      have ge := map_at gg ge
      have pe := map_at pj jp
      have fe := map_at nm nf
      rw [← le] at ge
      exact ⟨P,pe.symm ▸ (fe.symm ▸ (ge.symm ▸ shape))⟩
    · rintro ⟨P,shape⟩
      have ll := lm.2 _ hi
      exact ⟨_,_,_,_,P,ll.2,(gg.2 _ ll.1).2,(pj.2 _ hi).2,(nm.2 _ hi).2,shape⟩
  obtain ⟨mm,rr⟩ := r.map (by
    intro i hi
    obtain ⟨P,a,ha⟩ := each _ hi
    refine ⟨a,(full _).mpr (supportMap_iff.mp ha.2.2.1),(shapes i hi a).mpr ⟨P,ha⟩,?_⟩
    intro b _ hb
    obtain ⟨Q,hb⟩ := (shapes _ hi b).mp hb
    exact resampleShape_unique (er _ hi) hb ha)
  exact ⟨F,mm,fun i hi => (shapes _ hi _).mp (rr _ hi)⟩

end IU13B2.Dyadic.InternalTree.Loom
