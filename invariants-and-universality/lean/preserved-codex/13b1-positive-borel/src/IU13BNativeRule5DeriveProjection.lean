import IU13BNativeRule5DeriveWindow

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


theorem derive_registered_packet_bound {δ H τ W α A Raw Names Pack Pool L : V.obj}
    (od : V.Ordinal δ) (h : levels V δ H)
    (td : V.mem τ δ) (w : levels V τ W) (ad : V.mem α δ)
    (ta : V.mem τ α) (ha : Inaccessible V α) (wa : levels V α A)
    (raw : V.sub Raw (V.app W τ)) (prod : V.Product Raw Names Pack)
    (names : ∀ m, V.mem m Names → ∃ D, V.sub D V.omega ∧ V.Map m D Pool)
    (lang : ∀ i, V.mem i δ → ∀ p, V.mem p (V.app L i) ↔ V.mem p Pack ∧
      ordinaryFrozenLanguagePair V (V.app H i) i p) :
    ∀ i, V.mem i α → V.sub (V.app L i) (V.app A α) := by
  have lower : V.sub Raw (V.app A α) := by
    rw [← h.agree wa od (below_top ad) (at_top _ _)]
    rw [← h.agree w od (below_top td) (at_top _ _)] at raw
    exact fun _ hr => h.mono od (below_top ad) ta _ (raw _ hr)
  intro i ia
  have read := lang _ (od.1 _ ad _ ia)
  rw [h.agree wa od (below_top ad) (below_top ia)] at read
  exact native_packet_bounded_with_unbounded_names ha wa ia lower prod names read

/-- The signed read at the requested i gives the forward implication.
For the converse, a second read strictly below α suffices, by choosing
a row containing the code. The assignment and the lower bank S never
change between the two reads. -/
theorem derive_signed_projection {δ H τ W α A X Y j Pack L B S a Truth Cut Signed : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (td : V.mem τ δ) (w : levels V τ W)
    (ad : V.mem α δ) (ta : V.mem τ α) (ha : Inaccessible V α) (wa : levels V α A)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (sx : V.mem Signed X)
    (sub : V.sub α (V.app j τ)) (low : V.sub (V.app A α) Y)
    (sign : ∀ p, V.mem p (V.app A α) → (V.mem p Signed ↔ V.mem p (V.app j Signed)))
    (lang : ∀ i, V.mem i δ → ∀ p, V.mem p (V.app L i) ↔ V.mem p Pack ∧
      ordinaryFrozenLanguagePair V (V.app H i) i p)
    (types : ∀ i, V.mem i δ → typeTruth V (V.app L i) S a (V.app B i))
    (rows : ∀ p i, V.mem (V.ordered p i) Truth ↔
      V.mem i δ ∧ V.mem p (V.app L i) ∧ V.atPair S p a)
    (tags : FrozenTags V Cut Truth V.empty V.one Signed)
    (fits : ∀ i, V.mem i α → V.sub (V.app L i) (V.app A α)) :
    ∀ i, V.mem i α → ∀ p, V.mem p (V.app B i) ↔
      V.mem p (V.app L i) ∧ V.mem p (V.app j (V.app B τ)) := by
  have od := d.1.1
  have ts := inaccessible_succ_mem d td
  have wr : V.mem W (V.app H δ) := by
    have rr : V.mem (V.app H (V.succ τ)) (V.app H δ) :=
      (h.2 _ (at_top _ _) _).mpr ⟨_,ts,fun _ x => x⟩
    obtain ⟨_,wm⟩ := w.1
    refine rank_map_mem d h (h.ordinals od (at_top _ _) _ ts) rr ⟨wm.1,?_⟩
    intro b bt
    refine ⟨?_,(wm.2 _ bt).2⟩
    rw [← h.agree w od (below_top td) bt]
    exact (h.2 _ (below_top ts) _).mpr ⟨b,bt,fun _ m => m⟩
  have tr := inc _ (h.ordinals od (at_top _ _) _ td)
  have bx : V.mem (V.app B τ) X := inc _ (h.lift_subset wa od ad
    (fun _ pb => fits _ ta _ (((types _ td) _).mp pb).1))
  have reg := derived_image_contains_levels e tx ty (inc _ wr) tr w ha.1.1 wa sub low
  have transfer := derive_window_transfer e tx ty (inc _ wr) sx bx
    (derive_source_window od h td w lang types rows tags)
  have ord := wa.ordinals ha.1.1 (at_top _ _)
  have one := ord _ (ha.1.1.1 _ ha.2.1 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1))
  have pair {x y} (hx : V.mem x (V.app A α)) (hy : V.mem y (V.app A α)) :=
    rank_limit_closed_ordered wa ha.1.1 (inaccessible_no_last_rank ha) hx hy
  intro i ia p
  have id := od.1 _ ad _ ia
  rw [types _ id]
  constructor
  · rintro ⟨pl,hit⟩
    have pa := fits _ ia _ pl
    have pi := pair pa (ord _ ia)
    have tg : V.mem (derivedSignedTag V p i) (V.app A α) := pair one pi
    obtain ⟨R,ry,ir,_⟩ := reg _ ia
    exact ⟨pl,(transfer _ _ (low _ (ord _ ia)) ry ir _ (low _ pa) (low _ pi) (low _ tg)).1
      ((sign _ tg).mp ((derived_signed_tag_iff tags _ _).mpr ((rows _ _).mpr ⟨id,pl,hit⟩)))⟩
  · rintro ⟨pl,pj⟩
    have pa := fits _ ia _ pl
    obtain ⟨b,ba,bs⟩ := (wa.2 _ (at_top _ _) _).mp pa
    have sa := inaccessible_succ_mem ha ba
    have ps := pair pa (ord _ sa)
    have tg : V.mem (derivedSignedTag V p (V.succ b)) (V.app A α) := pair one ps
    obtain ⟨R,ry,sr,rs⟩ := reg _ sa
    have pr := rs p ((wa.2 _ (below_top sa) _).mpr ⟨b,at_top _ _,bs⟩)
    have read := (transfer _ _ (low _ (ord _ sa)) ry sr _ (low _ pa) (low _ ps) (low _ tg)).2 pj pr
    have truth := (derived_signed_tag_iff tags _ _).mp ((sign _ tg).mpr read)
    exact ⟨pl,((rows _ _).mp truth).2.2⟩

end IU13B1.RankClock.Rule5
