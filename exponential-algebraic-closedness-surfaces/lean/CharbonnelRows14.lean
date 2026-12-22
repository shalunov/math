module
public import CharbonnelEnvelope14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Rows
set_option linter.unusedSectionVars false
variable {X:Type} [TopologicalSpace X] {k K:ℕ}
def row (D:Set (X×ℝ)) (x:X) (v:Fin k→ℝ) := StrictMono v ∧ ∀i,(x,v i)∈D
def exactRow (D:Set (X×ℝ)) (x:X) (v:Fin k→ℝ) := StrictMono v ∧ range v = fieldSlice D x
def separated (D:Set (X×ℝ)) (δ:ℝ) (x:X) (v:Fin k→ℝ) := (∀i,(x,v i)∈D) ∧ ∀i j,i<j→v i+δ≤v j

theorem row_of_exact {D:Set (X×ℝ)} {x:X} {v:Fin k→ℝ} (h:exactRow D x v):row D x v:=
 ⟨h.1,fun i=>show v i∈fieldSlice D x from h.2 ▸ mem_range_self i⟩
theorem row_of_separated {D:Set (X×ℝ)} {x:X} {v:Fin k→ℝ} {δ:ℝ} (pos:0<δ) (h:separated D δ x v):row D x v:=
 ⟨fun i j hij=>(lt_add_of_pos_right _ pos).trans_le (h.2 i j hij),h.1⟩
theorem only_row {D:Set (X×ℝ)} {x:X} {v w:Fin k→ℝ} (h:exactRow D x v) (p:row D x w):w=v:=by
 have inc:range w ⊆range v:=by rw [h.2];rintro _ ⟨i,rfl⟩;exact p.2 i
 choose f eq using fun i=>inc (mem_range_self i)
 have inj:Function.Injective f:=by intro a b e;apply p.1.injective;rw [←eq a,←eq b,e]
 have onto:=Finite.surjective_of_injective inj
 apply p.1.eq_of_range_eq h.1 (Set.Subset.antisymm inc ?_)
 rintro _ ⟨i,rfl⟩;obtain ⟨j,rfl⟩:=onto i;exact ⟨j,(eq j).symm⟩

theorem row_gap {D:Set (X×ℝ)} {x:X} {v:Fin k→ℝ} (h:row D x v):∃n:ℕ,separated D (Many14.tubeRadius n) x v:=by
 classical
 have ev (p:Fin k×Fin k):∀ᶠ n in atTop,p.1<p.2→v p.1+Many14.tubeRadius n≤v p.2:=by
   by_cases hp:p.1<p.2
   · have pos:=sub_pos.mpr (h.1 hp)
     exact (Many14.radius_zero.eventually (eventually_lt_nhds pos)).mono fun n hn _=>by linarith
   exact Eventually.of_forall (fun _ a=>False.elim (hp a))
 obtain ⟨n,all⟩:=(eventually_all.mpr ev).exists
 exact ⟨n,h.2,fun i j=>all (i,j)⟩

theorem closed_selection {P:Set (X×(Fin k→ℝ))} (cl:IsClosed P) {V:Set (Fin k→ℝ)} (cp:IsCompact V):
 IsClosed {x|∃w∈V,(x,w)∈P}:=by
 let :CompactSpace V:=isCompact_iff_compactSpace.mp cp
 have c:IsClosed {z:X×V|(z.1,z.2.val)∈P}:=cl.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
 convert! isClosedMap_fst_of_compactSpace _ c using 1
 ext x;constructor
 · rintro ⟨w,hw,hp⟩;exact ⟨(x,⟨w,hw⟩),hp,rfl⟩
 rintro ⟨⟨y,w⟩,hp,rfl⟩;exact ⟨w,w.prop,hp⟩

theorem closed_all {T:Type} {Y:Type} [TopologicalSpace Y] {P:Y→T→Prop} (h:∀t,IsClosed {y|P y t}):IsClosed {y|∀t,P y t}:=by
 rw [show {y|∀t,P y t}=⋂t,{y|P y t} by ext;simp];exact isClosed_iInter h

theorem sep_closed {D:Set (X×ℝ)} (cl:IsClosed D) (δ:ℝ):
 IsClosed {z:X×(Fin k→ℝ)|separated D δ z.1 z.2}:=by
 have C:IsClosed {z:X×(Fin k→ℝ)|∀i,(z.1,z.2 i)∈D}:=
    closed_all (fun i=>cl.preimage (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
 apply C.inter;apply closed_all;intro i;apply closed_all;intro j
 by_cases lt:i<j
 · simpa [lt] using (isClosed_le (((continuous_apply i).comp (continuous_snd (X:=X) (Y:=Fin k→ℝ))).add continuous_const)
                          ((continuous_apply j).comp continuous_snd) : IsClosed {z:X×(Fin k→ℝ)|z.2 i+δ≤z.2 j})
 simp [lt]

theorem finite_fibre_at_point {A:Set ℝ} (h:PieceCover K A) (thin:interior A=∅)
 {v:Fin k→ℝ} (inj:Function.Injective v) (inside:∀i,v i∈A):k≤K:=by
 classical
 obtain ⟨C,con,eq⟩:=h
 choose a ha using fun i=>mem_iUnion.mp (eq ▸ inside i)
 have sub (j:Fin K):(C j).Subsingleton:=by
   have no (x y:ℝ) (hx:x∈C j) (hy:y∈C j) (lt:x<y):False:=by
     have all:Ioo x y⊆A:=Ioo_subset_Icc_self.trans (((con j).ordConnected.out hx hy).trans (eq ▸ subset_iUnion C j))
     obtain ⟨w,hw⟩:=nonempty_Ioo.mpr lt
     have bad:=interior_maximal all isOpen_Ioo hw;rw [thin] at bad;exact bad
   intro x hx y hy;exact le_antisymm (le_of_not_gt (no y x hy hx)) (le_of_not_gt (no x y hx hy))
 have unique:Function.Injective a:=by intro i j e;exact inj (sub _ (ha i) (e.symm ▸ ha j))
 simpa using Fintype.card_le_of_injective a unique

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Rows
end
