module
public import CharbonnelCollision14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Rows
variable {X:Type} [TopologicalSpace X] {K k:ℕ}
theorem ranked_continuous {D:Set (X×ℝ)} (dc:IsClosed D) {B:Set (Fin k→ℝ)} (compactB:IsCompact B)
 {U:Set X} {f:X→Fin k→ℝ} (all:∀x∈U,exactRow D x (f x)) (bnd:∀x∈U,f x∈B) (good:Disjoint U (gapBad D)):
 ContinuousOn f U:=by
 intro x hx
 obtain ⟨V,vo,xv,δ,pδ,sep⟩:=local_separation (fun h=>Set.disjoint_left.mp good hx h)
 have ho (y:X) (hy:y∈U) (yv:y∈V):separated D δ y (f y):=by
    let e:=all y hy
    have row:=row_of_exact e
    exact ⟨row.2,fun i j lt=>by have h:=sep y yv _ _ (row.2 i) (row.2 j) (e.1 lt);linarith⟩
 apply _root_.tendsto_nhds.mpr;intro O op mem
 let E:Set X:={y|∃w∈B \ O,separated D δ y w}
 have closed:IsClosed E:=closed_selection (sep_closed dc _) (compactB.diff op)
 have ex:x∈Eᶜ:=by
   rintro ⟨w,hw,ss⟩
   exact hw.2 (only_row (all x hx) (row_of_separated pδ ss) ▸ mem)
 filter_upwards [mem_nhdsWithin_of_mem_nhds (closed.isOpen_compl.mem_nhds ex),
   mem_nhdsWithin_of_mem_nhds (vo.mem_nhds xv),@self_mem_nhdsWithin _ _ x U] with y yo yv yu
 by_contra miss;exact yo ⟨f y,⟨bnd y yu,miss⟩,ho y yu yv⟩

def agrees (U A:Set X):Prop:=U⊆A ∨ Disjoint U A

theorem overfull [BaireSpace X] {D:Set (X×ℝ)} (dc:IsClosed D) (thin:interior D=∅)
 (caps:∀x,PieceCover K (fieldSlice D x)) {U:Set X} (op:IsOpen U) (un:U.Nonempty):
 ¬U⊆atLeast D (K+1):=by
 have hU:D=⋃_:ℕ,D:=by ext z;simp
 have good:=Fsigma_fibres (C:=fun _:ℕ=>D) (fun _=>dc) hU thin
 obtain ⟨x,hx,tr⟩:=(dense_of_mem_residual good).inter_open_nonempty U op un
 intro inc;obtain ⟨w,row⟩:=inc hx
 exact (Nat.not_succ_le_self K) (finite_fibre_at_point (caps x) tr row.1.injective row.2)

theorem choose_rows [BaireSpace X] {D:Set (X×ℝ)} (dc:IsClosed D) (thin:interior D=∅)
 (caps:∀x,PieceCover K (fieldSlice D x)) {U:Set X} (op:IsOpen U) (un:U.Nonempty)
 (tests:∀j,j≤K+1→agrees U (atLeast D j)):
 ∃k≤K,∃f:X→Fin k→ℝ,∀x∈U,exactRow D x (f x):=by
 classical
 let F:= (Finset.range (K+2)).filter (fun j=>U⊆atLeast D j)
 have h0:U⊆atLeast D 0:=by
    intro x _;exact ⟨Fin.elim0,fun i=>i.elim0,fun i=>i.elim0⟩
 have z:0∈F:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h0⟩
 obtain ⟨k,kF,maxK⟩:=Finset.exists_max_image F id ⟨0,z⟩
 obtain ⟨ks,inc⟩:=Finset.mem_filter.mp kF
 have kn:=Finset.mem_range.mp ks
 have limit:k≤K:=by
    by_contra! bigger;have eq:k=K+1:=by omega
    exact overfull dc thin caps op un (eq ▸ inc)
 have noNext:Disjoint U (atLeast D (k+1)):=by
   rcases tests (k+1) (by omega) with sub|h
   · have hz:k+1∈F:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),sub⟩
     exact False.elim ((Nat.not_succ_le_self k) (maxK _ hz))
   exact h
 have chosen (x:X):∃v:Fin k→ℝ,x∈U→exactRow D x v:=by
   by_cases h:x∈U
   · obtain ⟨v,hv⟩:=inc h
     exact ⟨v,fun _=>exact_of_max hv (fun bad=>Set.disjoint_left.mp noNext h bad)⟩
   exact ⟨0,fun h'=>False.elim (h h')⟩
 choose f hf using chosen
 exact ⟨k,limit,f,hf⟩

/-- On every open base patch compatible with the finite rank tests and
one positive limiting collision test, a closed thin, vertically bounded
frontier envelope consists of finitely many *continuous* disjoint ordered
sections. On this same patch the sections have fully positive descriptions
by existential tuples; no uniqueness test or complement is used. -/
theorem sheets [BaireSpace X] {D:Set (X×ℝ)} (dc:IsClosed D) (thin:interior D=∅)
 (caps:∀x,PieceCover K (fieldSlice D x)) {a b:ℝ} (height:∀p∈D,p.2∈Icc a b)
 {U:Set X} (op:IsOpen U) (un:U.Nonempty)
 (tests:∀j,j≤K+1→agrees U (atLeast D j)) (gaps:agrees U (gapBad D)):
 ∃k≤K,∃f:X→Fin k→ℝ,ContinuousOn f U ∧
 (∀x∈U,exactRow D x (f x)) ∧
 ∀x∈U,∀i t,f x i=t ↔ ∃v:Fin k→ℝ,row D x v ∧ v i=t:=by
 classical
 obtain ⟨k,limit,f,hf⟩:=choose_rows dc thin caps op un tests
 let B:Set (Fin k→ℝ):= Set.pi univ (fun _=>Icc a b)
 have cp:IsCompact B:=isCompact_univ_pi fun _=>isCompact_Icc
 have bound (x:X) (hx:x∈U):f x∈B:=fun i _=>height _ ((row_of_exact (hf x hx)).2 i)
 have good:=gaps.resolve_left (useful_gap dc cp op un hf bound)
 refine ⟨k,limit,f,ranked_continuous dc cp hf bound good,hf,?_⟩
 intro x hx i t;constructor
 · exact fun eq=>⟨f x,row_of_exact (hf x hx),eq⟩
 rintro ⟨v,hv,eq⟩;simpa [only_row (hf x hx) hv] using eq
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Rows
end
