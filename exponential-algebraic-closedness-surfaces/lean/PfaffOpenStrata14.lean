module
public import PfaffContactProfile14
public import MinorSectors14
public import AllChartInput14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
open EAC.ResultI.Count.HP.Uniform Uniform.Minor14 Uniform.Generic14 Uniform.SurfaceCount Uniform.SurfaceSigns Uniform.Tame14 Geo
variable {I J:Type} {d p N:ℕ}

abbrev Key (p:ℕ) (J:Type):=Σ k:Fin (p+1),Fin k.val→J
def tag (Q:J→TConstraint I d) (g:(I→ℝ)→Space p→Space d) (q:I→ℝ) (v:Space p) : Key p J→Bool :=
  fun k=>decide (minorGram (fun j=>pullRow (Q j) g) k.2 q v≠0)

theorem tag_format [Fintype J] (Q:J→TConstraint I d) {g:(I→ℝ)→Space p→Space d} (hg:enc false g)
    (t:Key p J→Bool) : Format false (fun q=>{v|tag Q g q v=t}) := by
  classical
  apply format_of;intro α U q v hq hv
  apply (Form.all (fun a (k:Key p J)=>tag Q g (q a) (v a) k=t k) (fun k=>?_)).congr
  · intro a;exact funext_iff.symm
  let B:=fun j=>pullRow (Q j) g
  have hg':SliceGraph false (minorGram B k.2):=gram_graph _ (fun j i=>pullRow_graph (Q j) hg i) _
  have t0:=hg' hq hv (Uniform.c 0)
  cases e:t k with
  | false=>exact t0.congr (fun _=>by simp [tag,ne_eq,B])
  | true=>exact t0.neg.congr (fun _=>by simp [tag,ne_eq,B])

def TrueRank (Q:J→TConstraint I d) (g:Space p→Space d) (q:I→ℝ) {L:Type} [Fintype L] (f:L→J) (v:Space p) :=
  Module.finrank ℝ (Submodule.span ℝ (range (fun i=>SurfaceSigns.part (((Q (f i)).instanceAt q).integral∘g) v)))

theorem tag_ranks (Q:J→TConstraint I d) (g:(I→ℝ)→Space p→Space d) (q:I→ℝ) {v w:Space p}
    (hv:DifferentiableAt ℝ (g q) v) (hw:DifferentiableAt ℝ (g q) w)
    (same:tag Q g q v=tag Q g q w) {L:Type} [Fintype L] (f:L→J) :
    TrueRank Q (g q) q f v=TrueRank Q (g q) q f w := by
  apply rank_of_tests (fun j=>SurfaceSigns.part (((Q j).instanceAt q).integral∘g q) v)
    (fun j=>SurfaceSigns.part (((Q j).instanceAt q).integral∘g q) w) f
  intro k t
  rw [show (fun j=>SurfaceSigns.part (((Q j).instanceAt q).integral∘g q) v)∘t =
    (fun j=>SurfaceSigns.part ((((Q∘t) j).instanceAt q).integral∘g q) v) from rfl,
    show (fun j=>SurfaceSigns.part (((Q j).instanceAt q).integral∘g q) w)∘t =
    (fun j=>SurfaceSigns.part ((((Q∘t) j).instanceAt q).integral∘g q) w) from rfl,li_pull_iff _ _ _ _ hv,li_pull_iff _ _ _ _ hw]
  let mat (u:Space p):Matrix (Fin k.val) (Fin p) ℝ:=fun i j=>pullRow (Q (t i)) g q u j
  change LinearIndependent ℝ (mat v).row ↔ LinearIndependent ℝ (mat w).row
  rw [←gram_test,←gram_test]
  exact decide_eq_decide.mp (congrFun same ⟨k,t⟩)

structure Patch (I J:Type) (d N:ℕ) (Q:J→TConstraint I d) where
  width:ℕ
  map:(I→ℝ)→Space width→Space d
  dom:(I→ℝ)→Set (Space width)
  defMap:enc false map
  defDom:Format false dom
  op:∀q,IsOpen (dom q)
  sm:∀q v,v∈dom q→ContDiffAt ℝ N (map q) v
  ranks:∀q v,v∈dom q→∀w,w∈dom q→∀ {L:Type} [Fintype L] (f:L→J),TrueRank Q (map q) q f v=TrueRank Q (map q) q f w

def Patch.image {Q:J→TConstraint I d} (a:Patch I J d N Q) (q:I→ℝ):Set (Space d):=a.map q '' a.dom q
def Covered (Q:J→TConstraint I d) (N:ℕ) (X:(I→ℝ)→Set (Space d)) :=
  ∃ k:ℕ,∃a:Fin k→Patch I J d N Q,∀q,X q=⋃i,(a i).image q

theorem Covered.single {Q:J→TConstraint I d} (a:Patch I J d N Q) : Covered Q N a.image := by
  exact ⟨1,fun _=>a,fun _=>by rw [iUnion_const]⟩

theorem Covered.join {Q:J→TConstraint I d} {L:Type} [Fintype L] {S:L→(I→ℝ)→Set (Space d)}
    (h:∀i,Covered Q N (S i)) {X:(I→ℝ)→Set (Space d)} (eq:∀q,X q=⋃i,S i q) :
    Covered Q N X := by
  classical
  choose k a ha using h
  let e:=Fintype.equivFin (Σi,Fin (k i))
  refine ⟨_,fun j=>a (e.symm j).1 (e.symm j).2,fun q=>?_⟩
  rw [eq];ext z;constructor
  · intro hz;obtain ⟨i,hi⟩:=mem_iUnion.mp hz;obtain ⟨j,hj⟩:=mem_iUnion.mp ((ha i q) ▸ hi)
    exact mem_iUnion.mpr ⟨e ⟨i,j⟩,by dsimp only [];rw [e.symm_apply_apply];exact hj⟩
  intro hz;obtain ⟨j,hj⟩:=mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨(e.symm j).1,(ha _ q).symm ▸ mem_iUnion.mpr ⟨_,hj⟩⟩

theorem low_exact [Fintype I] {E:(I→ℝ)→Set (Space (p+1))} (hE:Format false E):
    ∃K:ℕ,∃ g:Fin K→(I→ℝ)→Space p→Space (p+1), (∀i,enc false (g i)) ∧
      (∀i,Format false (activeImage E (g i))) ∧
      ∀q,DimLE p (E q)→{z∈E q|inBox z}=⋃i,g i q '' activeImage E (g i) q := by
  cases p with
  | succ p=>exact intrinsic_exact (p:=p+1) scalar_false (fun h=>by cases h) hE (by omega)
  | zero=>
    obtain ⟨K,f,hf,hit⟩:=sheets scalar_false hE
    let g (i:Fin K) (q:I→ℝ) (u:Space 0):Space 1:=fun _=>f i q u
    have hg (i):enc false (g i):=fun _=>hf i
    refine ⟨K,g,hg,fun i=>active_form hE (hg i),fun q hd=>?_⟩
    ext z;constructor
    · rintro ⟨hz,hb⟩
      let u:Space 0:=0
      have eqz:Local.put (z 0) u=z:=by funext i;fin_cases i;rfl
      have empty:=semi_bad_interior hE q hd
      rw [(isOpen_discrete _).interior_eq] at empty
      obtain no|⟨i,hi⟩:=hit q u (z 0) (eqz.symm ▸ hz)
      · exact (empty ▸ no : u∈(∅:Set (Space 0))).elim
      have e:g i q u=z:=by funext k;fin_cases k;exact hi
      exact mem_iUnion.mpr ⟨i,u,⟨fun j=>j.elim0,e.symm ▸ hb,e.symm ▸ hz⟩,e⟩
    intro h;obtain ⟨_,_,hu,rfl⟩:=mem_iUnion.mp h;exact ⟨hu.2.2,hu.2.1⟩

theorem Covered.union {Q:J→TConstraint I d} {X Y:(I→ℝ)→Set (Space d)} (h:Covered Q N X) (k:Covered Q N Y) :
    Covered Q N (fun q=>X q∪Y q) := by
  let D:Bool→(I→ℝ)→Set (Space d):=fun b=>if b then X else Y
  apply Covered.join (S:=D)
  · rintro (_|_);exact k;exact h
  intro q;ext z;constructor
  · rintro (hz|hz);exact mem_iUnion.mpr ⟨true,hz⟩;exact mem_iUnion.mpr ⟨false,hz⟩
  intro hz;obtain ⟨b,hb⟩:=mem_iUnion.mp hz;cases b;exact Or.inr hb;exact Or.inl hb

/-- Exact finite rank-compatible open charts of every boxed semialgebraic source
map.  Every genuine sublist of the primitive/coordinate first integrals has
constant differential rank on each retained open chart.  Singular strata are
recursively recharted with strictly smaller source dimension, not discarded. -/
theorem open_charts [Fintype I] [Fintype J] (Q:J→TConstraint I d) (N:ℕ) (pos:0<N)
    (p:ℕ) (F:(I→ℝ)→Set (Space p)) (hf:Format false F) (g:(I→ℝ)→Space p→Space d)
    (hg:enc false g) (boxed:∀q z,z∈F q→inBox z): Covered Q N (fun q=>g q '' F q) := by
  classical
  induction p with
  | zero=>
    let A:Patch I J d N Q := {
      width:=0
      map:=g
      dom:=F
      defMap:=hg
      defDom:=hf
      op:=fun q=>isOpen_discrete _
      sm:=fun q v _=>by
        have eq:g q=fun _=>g q v:=funext fun w=>congrArg _ (Subsingleton.elim w v)
        rw [eq];exact contDiffAt_const
      ranks:=fun q v _ w _ _ _ f=>congrArg (TrueRank Q (g q) q f) (Subsingleton.elim v w) }
    exact Covered.single A
  | succ p ih=>
    obtain ⟨U,hu,props⟩:=generic_smooth_maps (fun h: false=true=>by cases h) N hg
    let D (s:Key (p+1) J→Bool) (q:I→ℝ):=F q∩{v|tag Q g q v=s}
    have code s:Format false (D s):=hf.conj (tag_format Q hg s)
    have piece (s:Key (p+1) J→Bool): Covered Q N (fun q=>g q '' D s q) := by
      let A (q:I→ℝ):=interior (D s q)∩U q
      let E (q:I→ℝ):=D s q \ A q
      have ha:Format false A:=(interior_format (code s)).conj hu
      have he:Format false E:=(code s).conj ha.neg
      let patch:Patch I J d N Q := {
        width:=p+1
        map:=g
        dom:=A
        defMap:=hg
        defDom:=ha
        op:=fun q=>isOpen_interior.inter (props q).1
        sm:=fun q v hv=>(props q).2.2.2 _ hv.2
        ranks:=fun q v hv w hw _ _ f=>by
          have d1:=((props q).2.2.2 _ hv.2).differentiableAt (by exact_mod_cast pos.ne')
          have d2:=((props q).2.2.2 _ hw.2).differentiableAt (by exact_mod_cast pos.ne')
          exact tag_ranks Q g q d1 d2 ((interior_subset hv.1).2.trans (interior_subset hw.1).2.symm) f }
      have reg:Covered Q N (fun q=>g q '' A q):=Covered.single patch
      obtain ⟨L,b,hb,hd,exactE⟩:=low_exact he
      have subE (q):E q⊆F q:=fun _ h=>h.1.1
      have rest:Covered Q N (fun q=>g q '' E q):=by
        apply Covered.join (S:=fun i q=>(g q∘b i q) '' activeImage E (b i) q)
        · intro i
          apply ih (activeImage E (b i)) (hd i) (fun q=>g q∘b i q)
          · exact fun j=>comp_graph (g:=fun q v=>g q v j) (hb i) (hg j)
          · exact fun q _ hv=>hv.1
        intro q
        have dim:DimLE p (E q):=small_remainder (props q).2.1
        have boxeq:{z∈E q|inBox z}=E q:=by ext z;exact ⟨And.left,fun h=>⟨h,boxed q _ (subE q h)⟩⟩
        have cov: E q=⋃i,b i q '' activeImage E (b i) q:=boxeq ▸ exactE q dim
        rw [cov,image_iUnion];simp only [image_image,Function.comp_def]
      have eq:(fun q=>g q '' D s q)=(fun q=>(g q '' A q)∪(g q '' E q)):=by
        funext q;rw [←image_union];congr 1
        ext w;have sub:A q⊆D s q:=inter_subset_left.trans interior_subset
        constructor
        · intro h;by_cases hw:w∈A q;exact Or.inl hw;exact Or.inr ⟨h,hw⟩
        rintro (h|h);exact sub h;exact h.1
      rw [eq];exact reg.union rest
    apply Covered.join piece
    intro q;ext z;constructor
    · rintro ⟨v,hv,rfl⟩;exact mem_iUnion.mpr ⟨tag Q g q v,v,⟨hv,rfl⟩,rfl⟩
    intro h;obtain ⟨_,v,hv,rfl⟩:=mem_iUnion.mp h;exact ⟨v,hv.1,rfl⟩

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
end
