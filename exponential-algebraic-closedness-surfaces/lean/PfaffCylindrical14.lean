module
public import PfaffGlobalPieces14
public import FullWitness14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14 Uniform.SurfaceCount Uniform.SurfaceSigns Uniform.Capture14
open Geo
variable {S I : Type} {n m : ℕ}

def CutPieces (B : S→Set (Space n)) := ∀ {I : Type} [Fintype I] {F:(I→ℝ)→Set (Space n)},
  Format false F → ∃K,∀s q,PieceCover K (B s ∩ F q)
def cylinder (B : S→Set (Space n)) (s : S) := {w : Space (n+1) | Fin.tail w ∈ B s}
def clipped (B : S→Set (Space n)) (F : (I→ℝ)→Set (Space (n+1))) (s : S) (q : I→ℝ) :=
  {w∈cylinder B s ∩ F q | |w 0|≤1}
def sweepMap {L : Finset (Equation I n)} (j k : BandBranch L) (q : I→ℝ) (w : Space n × ℝ) : Space (n+1) :=
  Local.put ((1-w.2)*bfun j q w.1+w.2*bfun k q w.1) w.1
def sheetLift {L : Finset (Equation I n)} (j k : BandBranch L) (q : I→ℝ) (D : Set (Space n)) :=
  sweepMap j k q '' (D ×ˢ Ioo 0 1)

theorem lift_pieces {F : (I→ℝ)→Set (Space (n+1))} {L : Finset (Equation I n)} (j k : BandBranch L)
    {q : I→ℝ} {D : Set (Space n)} {K} (cover : PieceCover K D) (sub : D⊆PairDomain F j k q) :
    PieceCover K (sheetLift j k q D) := by
  obtain ⟨f,hf,eq⟩ := cover
  have inc i : f i⊆D := eq ▸ subset_iUnion f i
  have l := bfun_cont (x:=q) (D:=D) j (by rintro v hv;obtain ⟨a,d,h,_,_⟩ := sub hv;exact ⟨_,h⟩)
  have r := bfun_cont (x:=q) (D:=D) k (by rintro v hv;obtain ⟨a,d,_,h,_⟩ := sub hv;exact ⟨_,h⟩)
  have hc : ContinuousOn (sweepMap j k q) (D ×ˢ Ioo 0 1) := by
    apply continuousOn_pi.mpr;intro y
    cases y using Fin.cases with
    | zero =>
      have ml : MapsTo Prod.fst (D ×ˢ Ioo (0:ℝ) 1) D := fun _ hw=>hw.1
      exact ((continuousOn_const.sub continuous_snd.continuousOn).mul (l.comp continuous_fst.continuousOn ml)).add
        (continuous_snd.continuousOn.mul (r.comp continuous_fst.continuousOn ml))
    | succ y => exact ((continuous_apply y).comp continuous_fst).continuousOn
  refine ⟨fun i=>sheetLift j k q (f i),fun i=>((hf i).prod isPreconnected_Ioo).image _ (hc.mono fun _ h=>⟨inc i h.1,h.2⟩),?_⟩
  ext z;constructor
  · rintro ⟨⟨w,t⟩,⟨hw,ht⟩,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (eq ▸ hw)
    exact mem_iUnion.mpr ⟨i,(w,t),⟨hi,ht⟩,rfl⟩
  intro h;obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp h
  exact ⟨w,⟨inc i hw.1,hw.2⟩,rfl⟩

theorem clipped_pieces [Fintype I] {B : S→Set (Space n)} (hB : CutPieces B)
    {F : (I→ℝ)→Set (Space (n+1))} (hf : Format false F) :
    ∃K,∀s q,PieceCover K (clipped B F s q) := by
  obtain ⟨L,H⟩ := exact_sweeps hf
  let J := BandBranch L × BandBranch L
  have piece (i : J) := hB (pair_form hf i.1 i.2)
  choose k hk using piece
  refine ⟨_,fun s q=>pieces_join (fun i : J=>
    lift_pieces i.1 i.2 (hk i s q) inter_subset_right) ?_⟩
  ext z;constructor
  · rintro ⟨⟨hz,rel⟩,small⟩
    let w := Fin.tail z
    let path := fun (_:ℝ)=>w
    have he : Local.put (z 0) w=z := Fin.cons_self_tail z
    obtain ⟨j,k,t,D,r,hr,e⟩ := H q path (z 0) small ⟨0,he.symm ▸ rel⟩
    apply mem_iUnion.mpr
    refine ⟨(j,k),(w,r),⟨⟨hz,D⟩,hr⟩,?_⟩
    change Local.put _ w=z
    rw [←he] at e ⊢
    exact congrArg (fun t=>Local.put t w) e.symm
  intro h;obtain ⟨⟨j,k⟩,⟨w,t⟩,⟨⟨hb,D⟩,ht⟩,rfl⟩ := mem_iUnion.mp h
  obtain ⟨l,r,hl,hr,all⟩ := D
  refine ⟨⟨hb,?_⟩,?_⟩
  · change Local.put _ w∈F q
    rw [bfun_eq j hl,bfun_eq k hr];exact all t ht
  change |(1-t)*bfun j q w+t*bfun k q w|≤1
  apply swept_box F j k q (fun _=>w) _ 
  exact ⟨0,⟨l,r,hl,hr,all⟩,t,ht,rfl⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
