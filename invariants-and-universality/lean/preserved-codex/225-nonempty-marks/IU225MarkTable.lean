import IU225NoEmptySupport

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU225.BlockObservation
open IU225 IU225.AEToFull IU225.OrbitPairTest
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 6500

theorem markD {Γ : Type u} {C : Ctx M Γ} {a b : Γ → M.obj} {i j : Γ → N M}
    (ha : V C a) (hb : V C b) (hi : Num C i) (hj : Num C j) :
    D C (fun t => Mark (a t) (b t) (i t) (j t)) := by
  apply D.exR
  let x := RV.view (V.last C)
  exact ((getV ha.up hi.up).eq (V.degree x)).and (underD x (getV hb.up hj.up))

def markSet (A : ListCode M) (a b : M.obj) (j : N M) :=
  collect M (fun i => A.Pos i ∧ Mark a b i j)

theorem markSetV {Γ : Type u} {C : Ctx M Γ} (A : ListCode M)
    {a b : Γ → M.obj} {j : Γ → N M} (ha : V C a) (hb : V C b) (hj : Num C j) :
    V C (fun t => markSet A (a t) (b t) (j t)) := by
  unfold markSet IU225.collect
  apply V.pick (V.const _)
  apply D.all
  let i := Num.norm (V.last C.up)
  exact ((V.last C.up).mem (V.last C).up).iff
    (((V.last C.up).mem (V.const _)).and
      ((posD A i).and (markD ha.up.up hb.up.up i hj.up.up)))

theorem markSet_spec (A : ListCode M) (a b : M.obj) (j : N M) (i : M.obj) :
    M.mem i (markSet A a b j) ↔ M.mem i (nativeSites A) ∧ Mark a b (asN M i) j := by
  obtain ⟨c,h⟩ := sep M.omega (p := fun x => A.Pos (asN M x) ∧ Mark a b (asN M x) j)
    ((posD A (Num.norm (V.root M))).and
      (markD (V.const a) (V.const b) (Num.norm (V.root M)) (Num.const j)))
  unfold markSet IU225.collect
  rw [pick_spec (p := fun c => ∀ x, M.mem x c ↔
    M.mem x M.omega ∧ (A.Pos (asN M x) ∧ Mark a b (asN M x) j))
    h (fun z hz => M.ext z c fun x => (hz x).trans (h x).symm),
    h,native_sites_spec]
  exact and_assoc.symm

def markTable (A B : ListCode M) (a b : M.obj) :=
  IU222FO.array M (nativeSites B) (fun j => markSet A a b (asN M j))

theorem markTable_read (A B : ListCode M) (a b : M.obj) {j : N M} (hj : B.Pos j) :
    read M (markTable A B a b) j.v = markSet A a b j := by
  unfold markTable
  rw [IU222FO.array_read
    (IU222FO.array_spec (markSetV A (V.const a) (V.const b) (Num.norm (V.root M))))
    (native_site_mem B j hj),asN_v]

/-- The support predicate in the fair array is the original source
    and output comparison on the actual degree arrays. -/
theorem cone_iff_mark {A : ListCode M} {a b : M.obj} {r : Real M} (ha : Draw A r a)
    {i j : N M} (hi : A.Pos i) :
    IU222FO.Cone M
      (IU222FO.X M (nativeBases A) (IU221FO.sample (nativeSites A) (nativeNumbering A) r) i.v)
      (get b j) ↔ Mark a b i j := by
  have x := (ha.2 i hi).trans (native_physicalDegree A r hi).symm
  change get a i = degree _ at x
  constructor
  · intro h
    obtain ⟨z,e,v⟩ := h
    exact ⟨_,x,z,e.symm,v⟩
  · rintro ⟨y,e,z,f,p⟩
    exact ⟨z,f.symm,(sameDegree (x.symm.trans e)).trans p⟩

def NonemptyMarkTable (A B : ListCode M) (a b : M.obj) :=
  ∀ j : N M, B.Pos j →
    let S := read M (markTable A B a b) j.v
    IU222FO.Head M (nativeSites A) S ∧ S ≠ M.empty ∧
      ∀ i : N M, A.Pos i → (Has S i ↔ Mark a b i j)

/-- The full event gives one internally coded finite nonempty mark set
    for each target entry, and all mark sets are disjoint and legal.
    No global orbit normalization or matching certificate is assumed. -/
theorem full_nonempty_mark_table {A B : ListCode M} {F : M.obj} (ad : AD M)
    (f : Arrow A B F) (push : Pushes A B F) (s : IU222FO.FiniteSlices M) :
    Full (fun r => ∀ a, Draw A r a →
      (∃ b, Rows B b ∧ read M F (orbitOf A a) = orbitOf B b) ∧
      ∀ b, Rows B b → read M F (orbitOf A a) = orbitOf B b →
        MarkGeometry A B a b ∧ NonemptyMarkTable A B a b) := by
  obtain ⟨L,K,Z,fixed,part⟩ := nonempty_block_family ad f push s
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
  refine (IU225.FullBoth.full_both pd (pushed_disjoint_marks ad f push)).mono ?_
  intro r ⟨pr,gm⟩ a ha
  obtain ⟨_,ex,geom⟩ := gm a ha
  refine ⟨ex,fun b hb e => ⟨geom b hb e,?_⟩⟩
  intro j hj
  let q := lo j
  have hq := hj.2.1
  have qJ : M.mem q.v J := block_mem B hq
  let tr := IU221FO.sample I (nativeNumbering A) r
  let a₀ := IU222FO.draw M I (nativeBases A) tr
  have read_a : a = a₀ := same_draw ha (chart_draw A r)
  have k := pr _ qJ
  have w : read M H q.v = blockMap A B F q := by
    unfold H
    rw [block_family_read A B F qJ,asN_v]
  have bj : M.mem (get b j) (block B q (orbitOf B b)) :=
    (block_spec B hq hb _).mpr ⟨hi j,hj.2.2,congrArg (get b) hj.1.symm⟩
  have out : M.mem (get b j) (IU222FO.Output M I (nativeBases A) (read M H q.v) tr) := by
    unfold IU222FO.Output
    rw [w,blockMap_read A B F q (IU222FO.draw_degrees M _ _ _)]
    change M.mem (get b j) (block B q (read M F (orbitOf A a₀)))
    rwa [← read_a,e]
  obtain ⟨S,hS,h⟩ := (k.1 (get b j)).mp out
  have exactS := ((k.2.2 S hS).2 _).mp h
  have fS := fixed _ qJ
  have eqS : S = markSet A a b j := by
    apply M.ext
    intro i
    rw [markSet_spec]
    have eq := exactS.2 i
    refine eq.trans (and_congr_right fun ii => ?_)
    have ni := (native_sites_spec A i).mp ii
    let l : N M := ⟨i,ni.1⟩
    have v : A.Pos l := (asN_v l) ▸ ni.2
    simpa only [show asN M i = l from asN_v l] using cone_iff_mark (b:=b) (j:=j) ha v
  rw [markTable_read A B a b hj,← eqS]
  refine ⟨(fS.1.2 _ hS).1,fun z => fS.2 (z ▸ hS),?_⟩
  intro i hi
  rw [Has,eqS,markSet_spec,asN_v,and_iff_right (native_site_mem A i hi)]

end IU225.BlockObservation
