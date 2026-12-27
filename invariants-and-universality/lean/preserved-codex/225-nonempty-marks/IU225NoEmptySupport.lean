import IU225AllBlocks
import IU225DisjointMarks
import IU225Diffuse

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU225.BlockObservation
open IU225 IU225.AEToFull IU225.OrbitPairTest
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 6500

/-- The iid chart's degree array is the very same native draw,
    including exact domains and genuine indexed degree values. -/
theorem chart_draw (A : ListCode M) (r : Real M) :
    Draw A r (IU222FO.draw M (nativeSites A) (nativeBases A)
      (IU221FO.sample (nativeSites A) (nativeNumbering A) r)) := by
  let t := IU221FO.sample (nativeSites A) (nativeNumbering A) r
  let b := IU222FO.draw M (nativeSites A) (nativeBases A) t
  have d := IU222FO.drawn M (nativeSites A) (nativeBases A) t
  have eq (i : N M) (h : A.Pos i) : get b i = sample A r i :=
    (IU222FO.array_read d (native_site_mem A i h)).trans (native_physicalDegree A r h)
  refine ⟨?_,eq⟩
  intro z
  rw [d z]
  constructor
  · rintro ⟨p,h,rfl⟩
    have v := (native_sites_spec A p).mp h
    let i : N M := ⟨p,v.1⟩
    have hi : A.Pos i := (asN_v i) ▸ v.2
    refine ⟨i,hi,?_⟩
    exact congrArg (M.ordered p) ((IU222FO.array_read d h).symm)
  · rintro ⟨i,h,rfl⟩
    exact ⟨i.v,native_site_mem A i h,congrArg (M.ordered i.v)
      (IU222FO.array_read d (native_site_mem A i h))⟩

theorem same_draw {A : ListCode M} {r : Real M} {a b : M.obj}
    (ha : Draw A r a) (hb : Draw A r b) : a = b := by
  apply M.ext
  intro z
  rw [ha.1 z,hb.1 z]
  exact exists_congr (fun i => and_congr_right fun hi => by rw [ha.2 i hi,hb.2 i hi])

theorem empty_draw (a r : M.obj) : IU222FO.draw M M.empty a r = M.empty := by
  apply M.ext
  intro z
  rw [IU222FO.drawn M M.empty a r z]
  exact ⟨fun ⟨i,hi,_⟩ => (M.empty_spec i hi).elim,fun h => (M.empty_spec z h).elim⟩

theorem fixed_empty_piece (a K r : M.obj) :
    IU222FO.Piece M a K r M.empty = read M (read M K M.empty) M.empty := by
  unfold IU222FO.Piece IU222FO.Output
  rw [empty_draw]

/-- All target degrees avoid a fixed degree on one true full event,
    without a selected target labeling. -/
theorem draw_avoids_one (B : ListCode M) (ad : AD M) (x : Real M) :
    Full (fun r => ∀ b, Draw B r b → ∀ j, B.Pos j → get b j ≠ degree x) := by
  let P := fun j r => ¬Bounded (physicalDegree B r j) x
  let Q := fun r => ∀ j, M.mem j (nativeSites B) → P j r
  have c : IU222FO.CountableIn M (nativeSites B) := ⟨nativeNumbering B,native_numbered B⟩
  let law := IU222FO.fair_facts_of_ad M ad
  have D₁ : D (base M).up (fun t => P t.1 t.2) :=
    (boundedD (physicalDegreeV B (V.last (base M)) (V.root M).up) (RV.const x)).neg
  have D₂ : D (base M) Q := by
    exact D.all (((V.last (base M)).mem (V.const _)).imp
      (boundedD (physicalDegreeV B (V.root M).up (V.last (base M))) (RV.const x)).neg)
  have T : IU222FO.Typical M (nativeSites B) Q := law.simultaneous c c P D₁ fun j hj =>
    (Joined224.lower_null hj (nativeBases B) x).imp fun _ _ h e => h ((bounded_degree _ _).mp e)
  refine (numbered_typical_to_full ad (native_numbered B)
    (IU222FO.Dyadic.sample_region (nativeSites B) (nativeNumbering B) D₂) T).mono ?_
  intro r y b hb j hj e
  have z := y j.v (native_site_mem B j hj)
  unfold P at z
  rw [native_physicalDegree B r hj,← hb.2 _ hj,e] at z
  exact z ⟨x,rfl,TLe.refl x⟩

/-- There is no empty source support for a given target block under
    the actual principal Arrow/Pushes law. The argument treats that
    support's original fixed fiber as a constant finite set: any
    member would be a target atom, which contradicts the fair law. -/
theorem no_empty_block_support {A B : ListCode M} {F L K Z : M.obj}
    (ad : AD M) (f : Arrow A B F) (push : Pushes A B F) {q : N M} (hq : Has B.dom q)
    (fixed : IU222FO.Fixed M (nativeSites A) L K Z)
    (part : IU222FO.Typical M (nativeSites A) (fun r =>
      IU222FO.Partition M (nativeSites A) (nativeBases A) (blockMap A B F q) L K Z r)) :
    ¬ M.mem M.empty L := by
  intro hz
  let c : IU222FO.CountableIn M (nativeSites A) := ⟨nativeNumbering A,native_numbered A⟩
  let law := IU222FO.fair_facts_of_ad M ad
  obtain ⟨t,_,tp⟩ := IU222FO.realize law c part
  have fx := fixed.2 _ hz
  have fl := (tp.2.2 _ hz).1
  obtain ⟨e,range⟩ := fl.1
  let d := read M e (0 : N M).v
  have hmem := (range d).mpr ⟨0,fx.2.2.2,rfl⟩
  have fixedmem : M.mem d (read M (read M K M.empty) M.empty) := by
    rwa [fixed_empty_piece] at hmem
  obtain ⟨y,yd⟩ := (fx.2.1 _ (IU222FO.draw_degrees M M.empty (nativeBases A) t)).2 d hmem
  obtain ⟨E,hE⟩ := sep (M.power (arraySpace M))
    (p := fun o => M.mem d (block B q o))
    ((V.const d).mem (blockV B (Num.const q) (V.root M)))
  let H := blockMap A B F q
  have D₀ : D (base M) (fun r =>
      IU222FO.Partition M (nativeSites A) (nativeBases A) H L K Z r) :=
    IU222FO.d_partition (V.const _) (V.const _) (V.const _) (V.const _) (V.const _)
      (V.const _) (V.root M)
  have ph := numbered_typical_to_full ad (native_numbered A)
    (IU222FO.Dyadic.sample_region (nativeSites A) (nativeNumbering A) D₀) part
  have source : Full (Pull A F E) := ph.mono fun r p a ha => by
    let tr := IU221FO.sample (nativeSites A) (nativeNumbering A) r
    let a₀ := IU222FO.draw M (nativeSites A) (nativeBases A) tr
    have ha₀ : Draw A r a₀ := chart_draw A r
    have ea : a = a₀ := same_draw ha ha₀
    have memPiece : M.mem d (IU222FO.Piece M (nativeBases A) K tr M.empty) :=
      (fixed_empty_piece _ _ _).symm ▸ fixedmem
    have dz : M.mem d (IU222FO.Output M (nativeSites A) (nativeBases A) H tr) :=
      (p.1 d).mpr ⟨M.empty,hz,memPiece⟩
    change M.mem d (read M H a₀) at dz
    unfold H at dz
    rw [blockMap_read A B F q (IU222FO.draw_degrees M _ _ _)] at dz
    change M.mem d (block B q (read M F (orbitOf A a₀))) at dz
    rw [← ea] at dz
    obtain ⟨b,_,h⟩ := f.typed a ha.rows
    exact (hE _).mpr ⟨h.symm ▸ orbitMem B b,dz⟩
  have target : Full (Event B E) := (push E).mp source
  have bad : Full (fun _ : Real M => False) :=
    (IU225.FullBoth.full_both target (draw_avoids_one B ad y)).mono (fun r ⟨v,s⟩ => by
      obtain ⟨b,h⟩ := draw_exists B r
      have u := ((hE _).mp (v b h)).2
      obtain ⟨i,hi,eq⟩ := (block_spec B hq h.rows d).mp u
      exact s _ h _ ((B.pos_pair _ _).mpr ⟨hq,hi⟩) (eq.symm.trans yd.symm))
  exact IU225.Avoid.noAtom B 0 y (bad.mono fun _ h => h.elim)

/-- Simultaneous genuine support families, with the empty mark removed
    for every target block.  Only actual FiniteSlices is still assumed. -/
theorem nonempty_block_family {A B : ListCode M} {F : M.obj} (ad : AD M)
    (f : Arrow A B F) (push : Pushes A B F) (s : IU222FO.FiniteSlices M) :
    ∃ L K Z,
      (∀ q, M.mem q (nativeBlocks B) →
        IU222FO.Fixed M (nativeSites A) (read M L q) (read M K q) (read M Z q) ∧
        ¬ M.mem M.empty (read M L q)) ∧
      IU222FO.Typical M (nativeSites A) (fun r => ∀ q, M.mem q (nativeBlocks B) →
        IU222FO.Partition M (nativeSites A) (nativeBases A) (read M (blockFamily A B F) q)
          (read M L q) (read M K q) (read M Z q) r) := by
  obtain ⟨L,K,Z,h,t⟩ := block_family_support ad f s
  refine ⟨L,K,Z,fun q hq => ⟨h q hq,?_⟩,t⟩
  apply no_empty_block_support ad f push ((native_blocks B q).mp hq).2 (h q hq)
  exact t.imp fun r _ e => by simpa only [block_family_read A B F hq] using e q hq

end IU225.BlockObservation
