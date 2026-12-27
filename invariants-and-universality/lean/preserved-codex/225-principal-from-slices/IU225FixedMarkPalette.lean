import IU225MarkTable
import IU225ReindexFull

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU225.BlockObservation
open IU225 IU225.AEToFull IU225.OrbitPairTest
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 6500

/-- For each actual target block, the set of possible finite source
    marks is the same internally coded roster on every good draw. -/
def MarkPalette (A B : ListCode M) (L a b : M.obj) :=
  ∀ q : N M, Has B.dom q →
    (∀ j : N M, B.Pos j → lo j = q → M.mem (markSet A a b j) (read M L q.v)) ∧
    ∀ S, M.mem S (read M L q.v) →
      ∃ j : N M, B.Pos j ∧ lo j = q ∧ markSet A a b j = S

theorem exact_markSet {A : ListCode M} {a b S : M.obj} {r : Real M} (ha : Draw A r a)
    {j : N M} (ex : IU222FO.Exact M (nativeSites A) S (nativeBases A)
      (IU221FO.sample (nativeSites A) (nativeNumbering A) r) (get b j)) :
    S = markSet A a b j := by
  apply M.ext
  intro i
  rw [markSet_spec]
  refine (ex i).trans (and_congr_right fun ii => ?_)
  have ni := (native_sites_spec A i).mp ii
  let l : N M := ⟨i,ni.1⟩
  have v : A.Pos l := (asN_v l) ▸ ni.2
  simpa only [show asN M i = l from asN_v l] using cone_iff_mark (b:=b) (j:=j) ha v

theorem partition_reads_palette {A B : ListCode M} {F L K Z : M.obj} {r : Real M}
    {a b : M.obj} (ha : Draw A r a) (hb : Rows B b)
    (e : read M F (orbitOf A a) = orbitOf B b)
    (fixed : ∀ q, M.mem q (nativeBlocks B) →
      IU222FO.Fixed M (nativeSites A) (read M L q) (read M K q) (read M Z q))
    (part : ∀ q, M.mem q (nativeBlocks B) →
      IU222FO.Partition M (nativeSites A) (nativeBases A) (read M (blockFamily A B F) q)
        (read M L q) (read M K q) (read M Z q)
        (IU221FO.sample (nativeSites A) (nativeNumbering A) r)) :
    MarkPalette A B L a b := by
  let tr := IU221FO.sample (nativeSites A) (nativeNumbering A) r
  let a₀ := IU222FO.draw M (nativeSites A) (nativeBases A) tr
  have ea : a = a₀ := same_draw ha (chart_draw A r)
  intro q hq
  have qJ := block_mem B hq
  have rf : read M (blockFamily A B F) q.v = blockMap A B F q := by
    rw [block_family_read A B F qJ,asN_v]
  have oe : IU222FO.Output M (nativeSites A) (nativeBases A)
      (read M (blockFamily A B F) q.v) tr = block B q (orbitOf B b) := by
    unfold IU222FO.Output
    rw [rf,blockMap_read A B F q (IU222FO.draw_degrees M _ _ _)]
    change block B q (read M F (orbitOf A a₀)) = _
    rw [← ea,e]
  have p := part _ qJ
  constructor
  · intro j hj l
    have bmem : M.mem (get b j) (block B q (orbitOf B b)) := by
      apply (block_spec B hq hb _).mpr
      refine ⟨hi j,by simpa only [l] using hj.2.2,?_⟩
      rw [← l,hj.1]
    obtain ⟨S,hS,x⟩ := (p.1 (get b j)).mp (oe.symm ▸ bmem)
    have ex := ((p.2.2 S hS).2 _).mp x
    rw [← exact_markSet ha ex.2]
    exact hS
  · intro S hS
    have c := fixed _ qJ
    obtain ⟨v,roster⟩ := (p.2.2 S hS).1.1
    let d := read M v (0 : N M).v
    have y := (roster d).mpr ⟨0,(c.2 S hS).2.2.2,rfl⟩
    have eh := ((p.2.2 S hS).2 d).mp y
    have dmem : M.mem d (block B q (orbitOf B b)) := oe ▸ eh.1
    obtain ⟨i,hi,eq⟩ := (block_spec B hq hb d).mp dmem
    refine ⟨cp q i,(B.pos_pair _ _).mpr ⟨hq,hi⟩,lo_cp _ _,?_⟩
    exact (exact_markSet ha (eq ▸ eh.2)).symm

structure StableMarks (A B : ListCode M) (L a b : M.obj) : Prop where
  geom : MarkGeometry A B a b
  table : NonemptyMarkTable A B a b
  palette : MarkPalette A B L a b

theorem stable_marks {A B : ListCode M} {F : M.obj} (ad : AD M)
    (f : Arrow A B F) (push : Pushes A B F) (s : IU222FO.FiniteSlices M) :
    ∃ L, Full (fun r => ∀ a, Draw A r a →
      (∃ b, Rows B b ∧ read M F (orbitOf A a) = orbitOf B b) ∧
      ∀ b, Rows B b → read M F (orbitOf A a) = orbitOf B b → StableMarks A B L a b) := by
  obtain ⟨L,K,Z,fix,part⟩ := nonempty_block_family ad f push s
  let I := nativeSites A
  let J := nativeBlocks B
  let H := blockFamily A B F
  let P := fun r => ∀ q, M.mem q J → IU222FO.Partition M I (nativeBases A)
    (read M H q) (read M L q) (read M K q) (read M Z q) r
  have d : D (base M) P := by
    apply D.all
    let q := V.last (base M)
    exact (q.mem (V.const J)).imp
      (IU222FO.d_partition (V.const I) (V.const _) ((V.const H).rd q)
        ((V.const L).rd q) ((V.const K).rd q) ((V.const Z).rd q) (V.root M).up)
  have pd := numbered_typical_to_full ad (native_numbered A)
    (IU222FO.Dyadic.sample_region I (nativeNumbering A) d) part
  refine ⟨L,(IU225.FullBoth.full_both pd (full_nonempty_mark_table ad f push s)).mono ?_⟩
  intro r ⟨pr,g⟩ a ha
  obtain ⟨ex,law⟩ := g a ha
  exact ⟨ex,fun b hb e =>
    let ⟨geom,table⟩ := law b hb e
    ⟨geom,table,partition_reads_palette ha hb e (fun q h => (fix q h).1) pr⟩⟩

theorem one_mark_label {A B : ListCode M} {L a b : M.obj} (h : StableMarks A B L a b)
    {j k : N M} (hj : B.Pos j) (hk : B.Pos k)
    (eq : markSet A a b j = markSet A a b k) : j = k := by
  apply byContradiction
  intro ne
  have jtab := h.table j hj
  rw [markTable_read A B a b hj] at jtab
  have non : ∃ i, M.mem i (markSet A a b j) := by
    apply byContradiction
    intro z
    apply jtab.2.1
    exact M.ext _ _ (fun i => ⟨fun hi => (z ⟨i,hi⟩).elim,fun h => (M.empty_spec _ h).elim⟩)
  obtain ⟨i,ia⟩ := non
  have ij := (markSet_spec A a b j i).mp ia
  have ik := (markSet_spec A a b k i).mp (eq ▸ ia)
  exact h.geom.2.2 _ j k ((native_sites_spec A i).mp ij.1).2 hj hk ne ⟨ij.2,ik.2⟩

/-- Equal fixed palettes produce an actual coded permutation of
    target positions, not an external bijection on labels. -/
theorem align_mark_palette {A B : ListCode M} {L a b a' b' : M.obj}
    (h : StableMarks A B L a b) (h' : StableMarks A B L a' b') :
    ∃ g, Perm B g ∧ ∀ j, B.Pos j → markSet A a b j = markSet A a' b' (g j) := by
  let R := fun j k => B.Pos k ∧ lo k = lo j ∧ markSet A a b j = markSet A a' b' k
  let g := fun j => pick (0 : N M) (R j)
  have w (j : N M) (hj : B.Pos j) : R j (g j) := by
    have u := (h.palette (lo j) hj.2.1).1 j hj rfl
    obtain ⟨k,hk,e,d⟩ := (h'.palette (lo j) hj.2.1).2 _ u
    have z : R j k := ⟨hk,e,d.symm⟩
    have x : g j = k := pick_spec z fun t u => one_mark_label h' u.1 hk (u.2.2.symm.trans d.symm)
    rw [x]; exact z
  refine ⟨g,⟨?_,fun j hj => (w j hj).1,fun j hj => (w j hj).2.1,?_,?_⟩,
    fun j hj => (w j hj).2.2⟩
  · apply graph_exists
    unfold g
    apply Num.pick
    let j := (Num.norm (V.root M)).up
    let k := Num.norm (V.last (base M))
    exact (posD B k).and ((k.lo.v.eq j.lo.v).congr (fun _ => ⟨N.ext,congrArg N.v⟩) |>.and
      ((markSetV A (V.const a) (V.const b) j).eq (markSetV A (V.const a') (V.const b') k)))
  · intro j k hj hk z
    apply one_mark_label h hj hk
    exact (w j hj).2.2.trans (z ▸ (w k hk).2.2.symm)
  · intro j hj
    have u := (h'.palette (lo j) hj.2.1).1 j hj rfl
    obtain ⟨k,hk,e,d⟩ := (h.palette (lo j) hj.2.1).2 _ u
    exact ⟨k,hk,one_mark_label h' (w k hk).1 hj ((w k hk).2.2.symm.trans d)⟩

end IU225.BlockObservation
