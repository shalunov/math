import IUGregoryActualFirstJumpEncodeDecode

namespace InvariantsUniversality.GregoryPairs
open Set Function MeasureTheory

/-- An ordered pair of points in distinct classes, with the actual
subspace measurable structure and literal left/right coordinates. -/
abbrev PairApart {Y : Type*} (E : Setoid Y) := {p : Y × Y // ¬ E.r p.1 p.2}

end InvariantsUniversality.GregoryPairs

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.GregoryPairs
open scoped Classical
universe x w

theorem firstJumpEncode_exact (q r : ValueList) :
    injectiveFirstJumpSetoid.r (firstJumpEncode q) (firstJumpEncode r) ↔ rawRangeSetoid.r q r :=
  normalizedOriginal_ranges_eq_iff q r

noncomputable def encodeFirstJumpApartPair (p : PairApart rawRangeSetoid) :
    PairApart injectiveFirstJumpSetoid :=
  ⟨(firstJumpEncode p.val.1,firstJumpEncode p.val.2),
    fun h => p.property ((firstJumpEncode_exact _ _).mp h)⟩

theorem encodeFirstJumpApartPair_measurable : Measurable encodeFirstJumpApartPair :=
  ((firstJumpEncode_measurable.comp (measurable_fst.comp measurable_subtype_coe)).prodMk
    (firstJumpEncode_measurable.comp (measurable_snd.comp measurable_subtype_coe))).subtype_mk

/-- A Borel saturated raw homogeneous domain gives a Borel saturated
domain on the genuine injective host. We construct it with the decoder
rather than claiming an arbitrary direct Borel image under normalization. -/
theorem actual_injectiveFirstJump_reads_from_raw_solution
    {X : Type x} [MeasurableSpace X] (F : Setoid X)
    {I : Type*} {W : I → Type w}
    (read : ∀ i,PairApart injectiveFirstJumpSetoid → W i)
    (inv : ∀ i (p r : PairApart injectiveFirstJumpSetoid),
      injectiveFirstJumpSetoid.r p.val.1 r.val.1 →
      injectiveFirstJumpSetoid.r p.val.2 r.val.2 → read i p = read i r)
    (H : Set ValueList) (mH : MeasurableSet H)
    (sat : ∀ p∈H,∀ q,rawRangeSetoid.r p q → q∈H)
    (f : X → H) (mf : Measurable f)
    (rf : ∀ a b,F.r a b ↔ rawRangeSetoid.r (f a).val (f b).val)
    (reads : ∀ i (a b c d : H) (ab : ¬ rawRangeSetoid.r a.val b.val)
      (cd : ¬ rawRangeSetoid.r c.val d.val),
      read i (encodeFirstJumpApartPair ⟨(a.val,b.val),ab⟩) =
        read i (encodeFirstJumpApartPair ⟨(c.val,d.val),cd⟩)) :
    ∃ (K : Set InjectiveFirstJumpList) (h : X → K),
      MeasurableSet K ∧ (∀ p∈K,∀ q,injectiveFirstJumpSetoid.r p q → q∈K) ∧ Measurable h ∧
      (∀ a b,F.r a b ↔ injectiveFirstJumpSetoid.r (h a).val (h b).val) ∧
      ∀ i (a b c d : K) (ab : ¬ injectiveFirstJumpSetoid.r a.val b.val)
        (cd : ¬ injectiveFirstJumpSetoid.r c.val d.val),
        read i ⟨(a.val,b.val),ab⟩ = read i ⟨(c.val,d.val),cd⟩ := by
  let dec (p : InjectiveFirstJumpList) := firstJumpDecode p.val
  let K : Set InjectiveFirstJumpList :=
    {p | range p.val = range (normalizedOriginal (dec p)) ∧ dec p ∈ H}
  have mdec : Measurable dec := firstJumpDecode_measurable.comp measurable_subtype_coe
  have mK : MeasurableSet K :=
    (measurable_rawRangeSetoid.preimage
      (measurable_subtype_coe.prodMk (normalizedOriginal_measurable.comp mdec))).inter
      (mH.preimage mdec)
  have eIn (p : H) : firstJumpEncode p.val ∈ K := by
    have h : range (dec (firstJumpEncode p.val)) = range p.val :=
      firstJumpDecode_range_of_encoded_range _ _ rfl
    exact ⟨(normalizedOriginal_ranges_eq_iff _ _).mpr h.symm,
      sat p.val p.property _ h.symm⟩
  let h (a : X) : K := ⟨firstJumpEncode (f a).val,eIn (f a)⟩
  have mh : Measurable h :=
    (firstJumpEncode_measurable.comp (measurable_subtype_coe.comp mf)).subtype_mk
  have satK (p : InjectiveFirstJumpList) (hp : p∈K) (q : InjectiveFirstJumpList)
      (e : injectiveFirstJumpSetoid.r p q) : q∈K := by
    change range p.val = range q.val at e
    have tq : range q.val = range (normalizedOriginal (dec p)) := e.symm.trans hp.1
    have d : range (dec q) = range (dec p) :=
      firstJumpDecode_range_of_encoded_range q.val (dec p) tq
    exact ⟨tq.trans ((normalizedOriginal_ranges_eq_iff _ _).mpr d.symm),
      sat (dec p) hp.2 (dec q) d.symm⟩
  refine ⟨K,h,mK,satK,mh,fun a b => (rf a b).trans (firstJumpEncode_exact _ _).symm,?_⟩
  let old (p : K) : H := ⟨dec p.val,p.property.2⟩
  have oldEq (p : K) : injectiveFirstJumpSetoid.r p.val (firstJumpEncode (old p).val) :=
    p.property.1
  have oldApart (p q : K) (ne : ¬ injectiveFirstJumpSetoid.r p.val q.val) :
      ¬ rawRangeSetoid.r (old p).val (old q).val := by
    intro e
    exact ne (injectiveFirstJumpSetoid.trans (oldEq p)
      (injectiveFirstJumpSetoid.trans ((firstJumpEncode_exact _ _).mpr e)
        (injectiveFirstJumpSetoid.symm (oldEq q))))
  intro i a b c d ab cd
  let A := encodeFirstJumpApartPair ⟨((old a).val,(old b).val),oldApart a b ab⟩
  let C := encodeFirstJumpApartPair ⟨((old c).val,(old d).val),oldApart c d cd⟩
  have ae : read i ⟨(a.val,b.val),ab⟩ = read i A :=
    inv i _ _ (oldEq a) (oldEq b)
  have ce : read i ⟨(c.val,d.val),cd⟩ = read i C :=
    inv i _ _ (oldEq c) (oldEq d)
  exact ae.trans ((reads i (old a) (old b) (old c) (old d) _ _).trans ce.symm)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_injectiveFirstJump_reads_from_raw_solution
