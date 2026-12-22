module
public import WrittenSpatial14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns Geo
variable {S I J : Type} {n : ℕ}
theorem boundary_of_pieces {P:S×ℝ→Prop} {K} (hp : ∀x,PieceCover K {t|P (x,t)}) :
    BoundaryFinite P := by
  refine ⟨2*K,fun x=>?_⟩
  obtain ⟨D,hD,eq⟩:=hp x;obtain ⟨T,hT,loc⟩:=union_stable D hD
  refine ⟨T,by simpa using hT,fun t h=>?_⟩
  change ∀ᶠy in 𝓝 t,y∈{s|P (x,s)} ↔ t∈{s|P (x,s)}
  rw [eq];exact loc t h
theorem written_sweep {v:S→ℝ→Space n} (hv:∀i,(writtenRing S).test (fun z:S×ℝ=>v z.1 z.2 i))
    (q:S→I→ℝ) {F:(I→ℝ)→Set (Space (n+1))} (hf:Format false F) {L:Finset (Equation I n)} (j k:BandBranch L) :
    BoundaryFinite (fun z:S×ℝ=>z.2∈swept F j k (q z.1) (v z.1)) := by
  let p (z:S×ℝ) := v z.1 z.2∈PairDomain F j k (q z.1)
  obtain ⟨K,H⟩:=written_pieces hv (written_path (q:=q) hv (pair_form hf j k))
  apply boundary_of_pieces (K:=K);intro x
  let D := v x '' {t|p (x,t)}
  have cover : PieceCover K D := H x
  have sub : D⊆PairDomain F j k (q x) := by rintro _ ⟨t,ht,rfl⟩;exact ht
  have proj := pieces_image (lift_pieces j k cover sub) (f:=fun w:Space (n+1)=>w 0) (continuous_apply _).continuousOn
  convert! proj using 1
  ext z;constructor
  · rintro ⟨t,h,s,hs,ey⟩
    exact ⟨sweepMap j k (q x) (v x t,s),⟨(v x t,s),⟨⟨t,h,rfl⟩,hs⟩,rfl⟩,ey.symm⟩
  rintro ⟨_,⟨⟨_,s⟩,⟨⟨t,ht,rfl⟩,hs⟩,rfl⟩,rfl⟩
  exact ⟨t,ht,s,hs,rfl⟩
theorem written_box {v:S→ℝ→Space n} (hv:∀i,(writtenRing S).test (fun z:S×ℝ=>v z.1 z.2 i))
    (q:S→I→ℝ) {F:(I→ℝ)→Set (Space (n+1))} (hf:Format false F) :
    BoundaryFinite (fun z:S×ℝ=>|z.2|≤1 ∧ z.2∈shadow F (q z.1) (v z.1)) := by
  obtain ⟨L,hl⟩ := exact_sweeps hf
  let J := BandBranch L × BandBranch L
  let P (i:J) := fun z:S×ℝ=>z.2∈swept F i.1 i.2 (q z.1) (v z.1)
  have hP (i:J) : BoundaryFinite (P i) := written_sweep hv q hf i.1 i.2
  have eq (z:S×ℝ) : (∃i,P i z) ↔ |z.2|≤1 ∧ z.2∈shadow F (q z.1) (v z.1) := by
    constructor
    · rintro ⟨⟨j,k⟩,h⟩;exact ⟨swept_box F j k _ _ _ h,swept_sub F j k _ _ h⟩
    rintro ⟨hh,hit⟩;obtain ⟨j,k,h⟩:=hl _ _ _ hh hit;exact ⟨⟨j,k⟩,h⟩
  simpa only [←eq] using finite_boolean_boundaries hP (fun h=>∃i,h i)
theorem written_shadow {v:S→ℝ→Space n} (hv:∀i,(writtenRing S).test (fun z:S×ℝ=>v z.1 z.2 i))
    (q:S→I→ℝ) {F:(I→ℝ)→Set (Space (n+1))} (hf:Format false F) :
    BoundaryFinite (fun z:S×ℝ=>z.2∈shadow F (q z.1) (v z.1)) := by
  let qp (z:S×ℝ) := Exact14.field (q z.1) z.2
  let vp (z:S×ℝ) := v z.1
  have h (i:Fin n) : (writtenRing (S×ℝ)).test (fun z : (S×ℝ)×ℝ=>vp z.1 z.2 i) := written_pull (hv i) Prod.fst
  exact unclip_boundary (written_box h qp (dilated_form hf))

theorem program_oracle_projection {P:J→S×ℝ→Prop} (hp:∀j,BoundaryFinite (P j))
    {v:S→ℝ→Space n} (hv:∀i,(writtenRing S).test (fun z:S×ℝ=>v z.1 z.2 i))
    (q:S→I→ℝ) (c:OracleRule I J (n+1)) :
    BoundaryFinite (fun z:S×ℝ=>∃t,c.holds (fun j u=>P j (z.1,u)) (q z.1) (Local.put z.2 (v z.1 t))) := by
  classical
  choose k d hd using fun j=>boundary_code (hp j)
  let par (x:S) : OracleRule.slots I J k→ℝ := Sum.elim (q x) (fun u=> d u.1 x u.2)
  have e (x:S) : OracleRule.decoded k (par x)=fun j u=>P j (x,u) := by
    funext j u;exact propext (hd j x u).symm
  have eb (x:S) : par x ∘ Sum.inl=q x := rfl
  have fixed := written_shadow hv par (c.compile k)
  change BoundaryFinite (fun z:S×ℝ=>∃t,c.holds (OracleRule.decoded k (par z.1)) (par z.1 ∘ Sum.inl)
    (Local.put z.2 (v z.1 t))) at fixed
  simpa only [e,eb] using fixed
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
