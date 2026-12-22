module
public import CharbonnelSortTests14
public import CharbonnelGlobalCells14
public import CapsuleSortKit14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
variable {P:Family} {n k:ℕ} {J:Type}
theorem split_sorted (H:SortKit P) {D:Set (Space (n+1))} (hD:P _ D)
 {X:J→Set (Space (n+1))} (front:∀j,frontier (X j)⊆D)
 {U:Set (Space n)} (up:P _ U) (op:IsOpen U) (co:IsPreconnected U) {f:Space n→Space k}
 (cf:ContinuousOn f U) (rows:∀x∈U,Rows.exactRow (pairs D) x (f x)): Sliced P U X:=by
 classical
 let Idx:=Fin k⊕Finset (Fin k)
 let cells (i:Idx):Set (Space (n+1)):=Sum.elim (fun j=>graph U (fun x=>f x j))
    (fun L=>unpackH n ⁻¹' Rows.band U f L) i
 let e:=Fintype.equivFin Idx
 refine ⟨_,cells∘e.symm,?_,?_⟩
 · ext z;constructor
   · intro hz
     have select:∃i:Idx,z∈cells i:=by
       rcases Rows.gapCover (f (Fin.tail z)) (z 0) with ⟨j,hj⟩|⟨L,hl⟩
       · refine ⟨.inl j,Fin.tail z,hz,?_⟩
         change Local.put (f (Fin.tail z) j) (Fin.tail z)=z;rw [hj];exact Uniform.ManyCapture14.put_tail z
       exact ⟨.inr L,hz,hl⟩
     obtain ⟨i,hi⟩:=select;exact mem_iUnion.mpr ⟨e i,by simpa [Function.comp_def] using hi⟩
   intro zmem;obtain ⟨a,ha⟩:=mem_iUnion.mp zmem
   change z∈cells (e.symm a) at ha
   rcases he:e.symm a with j|L <;> rw [he] at ha
   · obtain ⟨x,hx,rfl⟩:=ha;exact hx
   exact ha.1
 · intro a;change P _ (cells (e.symm a)) ∧ _
   rcases he:e.symm a with j|L
   · refine ⟨positive_graph H hD up rows j,Or.inr ⟨_,continuous_label cf j,?_⟩⟩
     change cells (e.symm a)=_;rw [he];rfl
   have con:=Rows.band_connected co cf (fun x hx=>(rows x hx).1) L
   refine ⟨positive_band H hD up rows L,Or.inl ?_⟩
   change IsOpen (cells (e.symm a)) ∧ IsPreconnected (cells (e.symm a)) ∧ ∀i,Disjoint (cells (e.symm a)) (frontier (X i))
   rw [he]
   refine ⟨(Rows.band_open op cf L).preimage (unpackH n).continuous,
     (unpackH n).isPreconnected_preimage.mpr con,?_⟩
   intro j;apply Set.disjoint_left.mpr;intro z hz hj
   have hx:Fin.tail z∈U:=hz.1
   have pt:z 0∈fieldSlice (pairs D) (Fin.tail z):=by
      change Local.put (z 0) (Fin.tail z)∈D;rw [Uniform.ManyCapture14.put_tail];exact front j hj
   obtain ⟨i,eq⟩:=((rows _ hx).2.symm ▸ pt : z 0∈range (f (Fin.tail z)))
   exact Rows.gap_avoids hz.2 i eq

/-- Verified local cylindrical sorting on the literal unbounded real line,
for every finite collection of marked positive sets. -/
theorem vertical_of_sortKit (H:SortKit P) (n:ℕ): VerticalStep P n:=by
 classical
 intro J inst X hX
 choose A hA cA sA cover using fun j=>H.envelope (hX j)
 let D:=⋃j,A j
 have cl:IsClosed D:=isClosed_iUnion_of_finite cA
 have thin:IsNowhereDense D:=IsNowhereDense.iUnion sA
 have pd:P _ D:=H.ops.join A hA
 have front (j:J):frontier (X j)⊆D:=(cover j).trans (subset_iUnion A j)
 obtain ⟨K,cap⟩:=H.cap pd
 let I:=Fin (K+2)⊕Bool
 let test (i:I):Set (Space n):=Sum.elim (fun j:Fin (K+2)=>Rows.atLeast (pairs D) j)
    (fun b:Bool=>if b then Rows.gapBad (pairs D) else Rows.escapeBad (pairs D)) i
 let e:=Fintype.equivFin I
 refine ⟨_,test∘e.symm,?_,?_⟩
 · intro i;change P _ (test (e.symm i));rcases e.symm i with j|b
   · exact positive_rank H pd _
   cases b;exact positive_escape H pd;exact positive_gap H pd
 · intro U up op co hmatch
   rcases U.eq_empty_or_nonempty with rfl|un
   · exact ⟨0,Fin.elim0,by ext;simp [cyl],fun i=>i.elim0⟩
   have mt (i:I):Rows.agrees U (test i):=by simpa [Rows.agrees,Function.comp_def] using hmatch (e i)
   have ranks (j:ℕ) (le:j≤K+1):Rows.agrees U (Rows.atLeast (pairs D) j):=mt (.inl ⟨j,by omega⟩)
   have small:interior (pairs D)=∅:=by
      change interior ((unpackH n).symm ⁻¹' D)=∅
      rw [←(unpackH n).symm.preimage_interior,cl.isNowhereDense_iff.mp thin,preimage_empty]
   obtain ⟨k,_,f,cf,rows,_⟩:=Rows.unbounded_sheets (D:=pairs D) (cl.preimage (unpackH n).symm.continuous)
     small cap op un ranks (mt (.inr true)) (mt (.inr false))
   exact split_sorted H pd front up op co cf rows

theorem positive_closed_complement {n:ℕ} {S:Set (Space n)} (p:Many14.Positive S):Many14.Positive Sᶜ:=
 global_complement Many14.positive_sortKit.ops (vertical_of_sortKit Many14.positive_sortKit) p
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
end
