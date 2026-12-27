import IU8101ArrayCode

/-! Finite or countable joint equivalence in the original carriers. -/
open IU16410 IU823FO IU8111
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500

theorem rangeD {d c R r : Γ → M.obj} (a : V A d) (b : V A c) (u : V A R) (v : V A r) :
    D A (fun t => RangeTest M (d t) (c t) (R t) (r t)) := by
  unfold RangeTest HasHit NearTest MarginTest Chosen Machine.Smallest Close Below Sets.atPair
  repeat' first | with_reducible apply scaleN | fo2

theorem edgeD {Y d c R E r s : Γ → M.obj} (k : V A Y) (a : V A d) (b : V A c)
    (u : V A R) (e : V A E) (v : V A r) (w : V A s) :
    D A (fun t => Edge M (Y t) (d t) (c t) (R t) (E t) (r t) (s t)) :=
  ((rangeD a b u v).and (rangeD a b u w)).and
    (((pointV k a b v).ord (pointV k a b w)).mem e)

def BlockEdge (M : Model.{u}) (X Dm C R E I r s : M.obj) :=
  Padded M I r ∧ Padded M I s ∧ ∀ i : N M, M.mem i.v I →
    Edge M (read M X i.v) (read M Dm i.v) (read M C i.v) (read M R i.v)
      (read M E i.v) (slice M r i) (slice M s i)

/-- A countable class is given by existence of an internal enumeration
with repetitions for each single point. No uniform choice of lists. -/
def CountableAt (M : Model.{u}) (Y E x : M.obj) :=
  ∃ l, On M M.omega l ∧ ∀ y, M.mem y Y ∧ M.atPair E x y ↔ ∃ i : N M, read M l i.v = y

structure CBER (M : Model.{u}) (X Dm C R E : M.obj) : Prop where
  codes : Codes M X Dm C R
  family : Family M X E
  borel : ∀ i : N M, let B := metricSquare M (read M X i.v) (read M Dm i.v)
    B.Borel (B.test (read M E i.v))
  countable : ∀ i : N M, ∀ x, M.mem x (read M X i.v) →
    CountableAt M (read M X i.v) (read M E i.v) x

variable {X Dm C R E I x y : M.obj} {B : Chart M} {f g : M.obj → M.obj}

theorem array_test (s : Stream B f) (Dm C R I : M.obj) :
    Test B (fun z => ArrayTest M Dm C R I (f z)) := by
  apply Test.and (padded_test s I)
  apply test_all
  · intro Δ W i z n v
    exact (n.v.mem (V.const I)).imp (rangeD ((V.const Dm).rd n.v) ((V.const C).rd n.v)
      ((V.const R).rd n.v) (sliceV (s.defn v) n))
  exact fun i => (test_const B _).imp (range_test (s.slice_stream i) _ _ _)

theorem block_test (h : CBER M X Dm C R E) (s : Stream B f) (t : Stream B g) (I : M.obj) :
    Test B (fun z => BlockEdge M X Dm C R E I (f z) (g z)) := by
  apply Test.and (padded_test s I)
  apply Test.and (padded_test t I)
  apply test_all
  · intro Δ W i z n v
    exact (n.v.mem (V.const I)).imp (edgeD ((V.const X).rd n.v)
      ((V.const Dm).rd n.v) ((V.const C).rd n.v) ((V.const R).rd n.v)
      ((V.const E).rd n.v) (sliceV (s.defn v) n) (sliceV (t.defn v) n))
  exact fun i => (test_const B _).imp
    (edge_test (h.codes.atCoord i) (s.slice_stream i) (t.slice_stream i) (h.borel i))

theorem packed_array (h : Codes M X Dm C R) (hx : M.mem x (Part M X I)) :
    ArrayTest M Dm C R I (pack M Dm C I x) := by
  refine ⟨pack_padded _ _ _ _ _,fun i hi => ?_⟩
  rw [slice_pack _ _ _ _ _ hi]
  exact code_passes (h.atCoord i) (((mem_part _ _ _ _).mp hx).2 _ hi)

theorem array_image (h : Codes M X Dm C R) (a : M.sub I M.omega) :
    (reals M).Borel (fun r => ∃ x, M.mem x (Part M X I) ∧ pack M Dm C I x = r.v) := by
  intro S σ
  obtain ⟨H,b,e⟩ := (array_test (identity_stream M) Dm C R I).borel S σ
  refine ⟨H,b,fun r => (e r).trans ⟨fun t => ⟨_,array_spec h a r.sub t⟩,?_⟩⟩
  rintro ⟨x,hx,eq⟩
  change ArrayTest M Dm C R I r.v
  rw [← eq]
  exact packed_array h hx

theorem block_packed (h : CBER M X Dm C R E) (a : M.sub I M.omega)
    (hx : M.mem x (Part M X I)) (hy : M.mem y (Part M X I)) :
    BlockEdge M X Dm C R E I (pack M Dm C I x) (pack M Dm C I y) ↔
      q M X E I x = q M X E I y := by
  have v (i : N M) (hi : M.mem i.v I) :
      Edge M (read M X i.v) (read M Dm i.v) (read M C i.v) (read M R i.v)
        (read M E i.v) (slice M (pack M Dm C I x) i) (slice M (pack M Dm C I y) i) ↔
        M.atPair (read M E i.v) (read M x i.v) (read M y i.v) := by
    have p := h.codes.atCoord i
    have u := ((mem_part _ _ _ _).mp hx).2 _ hi
    have w := ((mem_part _ _ _ _).mp hy).2 _ hi
    rw [Edge,slice_pack _ _ _ _ _ hi,slice_pack _ _ _ _ _ hi,
      and_iff_right ⟨code_passes p u,code_passes p w⟩,point_code p u,point_code p w]
  rw [q_eq h.family a hx hy]
  exact ⟨fun b j hj => (v ⟨j,a j hj⟩ hj).mp (b.2.2 _ hj),
    fun k => ⟨pack_padded _ _ _ _ _,pack_padded _ _ _ _ _,fun i hi => (v i hi).mpr (k _ hi)⟩⟩

theorem block_read (h : CBER M X Dm C R E) (a : M.sub I M.omega) (r s : Real M) :
    BlockEdge M X Dm C R E I r.v s.v ↔
      ∃ x y, M.mem x (Part M X I) ∧ M.mem y (Part M X I) ∧
        pack M Dm C I x = r.v ∧ pack M Dm C I y = s.v ∧ q M X E I x = q M X E I y := by
  constructor
  · intro b
    obtain ⟨u,k⟩ := array_spec h.codes a r.sub ⟨b.1,fun i hi => (b.2.2 i hi).1.1⟩
    obtain ⟨v,l⟩ := array_spec h.codes a s.sub ⟨b.2.1,fun i hi => (b.2.2 i hi).1.2⟩
    refine ⟨_,_,u,v,k,l,(block_packed h a u v).mp ?_⟩
    rwa [k,l]
  · rintro ⟨x,y,u,v,k,l,t⟩
    rw [← k,← l]
    exact (block_packed h a u v).mpr t

end IU8101.FO
