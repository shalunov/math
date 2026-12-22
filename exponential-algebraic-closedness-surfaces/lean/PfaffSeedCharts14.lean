module
public import PfaffCriticalCodes14
public import RecipeSlots14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14 Uniform.SurfaceCount Uniform.Tame14
open Uniform.ManyCapture14 Uniform.Minor14 Geo Many14 MvPolynomial
variable {I J:Type} {d p m n N:ℕ}

theorem unbounded_charts [Fintype I] [Fintype J] (Q:J→TConstraint I d) 
    (N:ℕ) (hn:0<N) {F:(I→ℝ)→Set (Space d)} (hF:Format false F) : Covered Q N F := by
  let D (q:I→ℝ):={u:Space (d+d)|inBox u ∧ quotientSlots u∈F q}
  have hd:Format false D:=format_of fun hq hu=>(Uniform.box_form hu).conj (evalFormat hF hq (quotient_terms hu))
  let g:=fun (_:I→ℝ) (v:Space (d+d))=>quotientSlots v
  have hg:enc false g:=fun j _ _ _ _ _ _ hv hy=>Uniform.eq (quotient_terms hv j) hy
  have eq:(fun q=>g q '' D q)=F:=by
    funext q;ext z;constructor
    · rintro ⟨u,⟨_,hu⟩,rfl⟩;exact hu
    intro hz;exact ⟨packSlots z,⟨pack_box _,by simpa only [quotient_pack] using hz⟩,quotient_pack z⟩
  exact eq ▸ open_charts Q N hn _ D hd g hg (fun _ _ h=>h.1)

def modelRows (I:Type) (e:Fin m→Bool) (j:Fin m→Fin d) (o:Fin n→Fin d) :
    labels m n→TConstraint I (d+m) :=
  Sum.elim (fun i=>.leaf (e i) (X ((j i).castAdd m)) (X (i.natAdd d)))
      (fun k=>.polynomial (X ((o k).castAdd m)))

def rawSet (e:Fin m→Bool) (j:Fin m→Fin d) (o:Fin n→Fin d)
    (F:(I→ℝ)→Set (Space (d+m))) (q:I→ℝ) := (fun w:Space d=>w∘o) '' {w|Many14.lift e j w∈F q}

variable (e:Fin m→Bool) (j:Fin m→Fin d) (o:Fin n→Fin d)
variable (a:Patch I (labels m n) (d+m) N (modelRows I e j o))

theorem row_out (q:I→ℝ) (x:Space a.width) : a.fn q Sum.inr x=(source (a.map q x))∘o := by
  funext k;simp [Patch.fn,joint,modelRows,TConstraint.instanceAt,specialise,Constraint.integral,source]

theorem row_leaves (q:I→ℝ) (x:Space a.width):
    a.fn q Sum.inl x=0 ↔ Many14.lift e j (source (a.map q x))=a.map q x := by
  let z:=a.map q x
  have val (i:Fin m): a.fn q Sum.inl x i=0 ↔ z (i.natAdd d)=value (e i) (z ((j i).castAdd m)) := by
    change (((modelRows I e j o (.inl i)).instanceAt q).integral z=0) ↔ _
    rw [←Constraint.holds_iff];simp only [modelRows,Sum.elim_inl,TConstraint.instanceAt,specialise,map_X,Constraint.holds,eval_X]
  constructor
  · intro h;funext k;cases k using Fin.addCases with
    | left t=>exact Fin.append_left .. 
    | right t=>change Many14.lift e j (source z) (t.natAdd d)=z (t.natAdd d)
               rw [Many14.lift,Fin.append_right];exact ((val t).mp (congrFun h t)).symm
  intro h;funext t
  apply (val t).mpr
  have eq:=congrFun h (t.natAdd d)
  simpa only [z,Many14.lift,Fin.append_right,source] using eq.symm

theorem raw_patch (q:I→ℝ) (D:Set (Space a.width)) :
    (fun w:Space d=>w∘o) '' {w|Many14.lift e j w∈a.map q '' D} =
    a.fn q Sum.inr '' {x∈D|a.fn q Sum.inl x=0} := by
  ext y;constructor
  · rintro ⟨w,⟨x,hx,eq⟩,rfl⟩
    have s:source (a.map q x)=w:=by rw [eq,source_lift]
    exact ⟨x,⟨hx,(row_leaves e j o a q x).mpr (by rw [s,eq])⟩,by rw [row_out,s]⟩
  rintro ⟨x,⟨hx,hz⟩,rfl⟩
  exact ⟨source (a.map q x),⟨x,hx,((row_leaves e j o a q x).mp hz).symm⟩,(row_out ..).symm⟩

theorem image_format {g:(I→ℝ)→Space p→Space d} (hg:enc false g)
    {D:(I→ℝ)→Set (Space p)} (hd:Format false D) : Format false (fun q=>g q '' D q) := by
  apply format_of;intro α U q y hq hy
  apply (Uniform.exV (fun a x=>x∈D (q a) ∧ ∀j,g (q a) x j=y a j) ?_).congr
  · intro a;simp only [mem_image,funext_iff]
  exact (evalFormat hd (fun j=>Uniform.old (hq j) p) (freshV false U p)).conj
    (Form.all _ (fun j=>hg j (fun k=>Uniform.old (hq k) p) (freshV false U p) (Uniform.old (hy j) p)))

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
end
