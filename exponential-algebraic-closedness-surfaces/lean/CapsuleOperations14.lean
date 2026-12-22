module
public import CapsuleRawOps14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14 Uniform.SurfaceCount Charbonnel
variable {A B I:Type} {d n m:ℕ}

theorem Raw.inter {F G:A→Set (Space d)} (a:Raw F) (b:Raw G) : Raw (fun q=>F q∩G q) := by
  exact a.combine b false id id

def cart (X:Set (Space n)) (Y:Set (Space m)) : Set (Space (n+m)) :=
  {z|z∘Fin.castAdd m∈X ∧ z∘Fin.natAdd n∈Y}
def joinVec (p:Space n×Space m):Space (n+m):=Fin.append p.1 p.2
theorem cart_eq (X:Set (Space n)) (Y:Set (Space m)) : cart X Y=joinVec '' (X×ˢY) := by
  ext z;constructor
  · intro h;refine ⟨(z∘Fin.castAdd m,z∘Fin.natAdd n),h,?_⟩
    funext i;cases i using Fin.addCases <;> simp [joinVec]
  rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
  exact ⟨(show Fin.append u v∘Fin.castAdd m=u from funext (fun i=>Fin.append_left _ _ _)).symm ▸ hu,
    (show Fin.append u v∘Fin.natAdd n=v from funext (fun i=>Fin.append_right _ _ _)).symm ▸ hv⟩
theorem joinVec_cont : Continuous (@joinVec n m) := by
  apply continuous_pi;intro i;cases i using Fin.addCases with
  | left i=>simp only [joinVec,Fin.append_left];exact (continuous_apply i).comp continuous_fst
  | right i=>simp only [joinVec,Fin.append_right];exact (continuous_apply i).comp continuous_snd

theorem Banked.reparam {F:A→Set (Space d)} (h:Banked F) (p:B→A) : Banked (F∘p) := by
  obtain ⟨k,C,H⟩:=h;exact ⟨k,C,fun a=>H (p a)⟩
theorem Banked.cart {F:A→Set (Space n)} {G:A→Set (Space m)} (h:Banked F) (g:Banked G) :
    Banked (fun a=>cart (F a) (G a)) := by
  obtain ⟨k,C,H⟩:=h;obtain ⟨l,D,U⟩:=g
  have raw:Raw (fun v:(Option (Fin k)→ℝ)×(Option (Fin l)→ℝ)=>Many14.cart (C.set v.1) (D.set v.2)):=
    (C.raw.reparam Prod.fst).combine (D.raw.reparam Prod.snd) false (Fin.castAdd m) (Fin.natAdd n)
  apply raw.flatten;intro a
  have O:=((H a).prod (U a)).image joinVec_cont
  simpa only [cart_eq] using O

theorem Banked.project {F:A→Set (Space n)} (h:Banked F) (π:Fin d→Fin n) :
    Banked (fun a=>(fun z:Space n=>z∘π) '' F a) := by
  obtain ⟨k,C,H⟩:=h;refine ⟨k,C.project π,fun a=>?_⟩
  have O:=(H a).image (continuous_pi fun i=>continuous_apply (π i))
  simpa only [Function.comp_def,show (C.project π).set=(fun q=>(fun z:Space n=>z∘π) '' C.set q) from funext (C.set_project π)] using O

theorem Obtained.union {Q P X:Type} [PseudoMetricSpace X] {W:Q→Set X} {V:P→Set X} {S T:Set X}
   (O:Obtained W S) (U:Obtained V T) : Obtained (fun t:Q×P=>W t.1∪V t.2) (S∪T) := by
  rcases O with ⟨q,Z,b,cp,lim,mono,rfl⟩;rcases U with ⟨p,Y,c,cp',lim',mono',rfl⟩
  refine ⟨fun i j=>(q i j,p i j),fun i=>Z i∪Y i,fun i j=>(b i j).union (c i j),
    fun i=>(cp i).union (cp' i),fun i=>?_,fun i j hij=>union_subset_union (mono hij) (mono' hij),?_⟩
  · apply ENNReal.tendsto_nhds_zero.mpr;intro ε he
    filter_upwards [ENNReal.tendsto_nhds_zero.mp (lim i) ε he,ENNReal.tendsto_nhds_zero.mp (lim' i) ε he] with j hj gj
    exact hausdorffEDist_union_le.trans (max_le hj gj)
  ext x;simp only [mem_union,mem_iUnion];aesop
theorem Banked.union {F G:A→Set (Space d)} (h:Banked F) (g:Banked G) :
    Banked (fun a=>F a∪G a) := by
  obtain ⟨k,C,H⟩:=h;obtain ⟨l,D,U⟩:=g
  exact ((C.raw.reparam (@Prod.fst (Option (Fin k)→ℝ) (Option (Fin l)→ℝ))).union
    (D.raw.reparam Prod.snd)).flatten (fun a=>(H a).union (U a))

theorem Banked.algebraic [Fintype I] {F:(I→ℝ)→Set (Space d)} (h:Format false F) (p:A→I→ℝ):
    Banked (F∘p) := (Raw.algebraic h p).banked

theorem norm_dist_form {α:Type} {U:Set (α→ℂ)} {z y:α→Space d} {r:α→ℝ}
    (hz:V false U z) (hy:V false U y) (hr:T false U r) : Form false U (fun a=>dist (z a) (y a)<r a) := by
  simpa only [dist_eq_norm] using Charbonnel.norm_lt_form (z:=fun a=>z a-y a) (fun i=>Uniform.sub (hz i) (hy i)) hr

theorem tubeForm {F:(I→ℝ)→Set (Space d)} (h:Format false F) :
    Format false (fun q:Option I→ℝ=>thickening (q none) (F (q∘some))) := by
  apply format_of;intro α U q z hq hz
  apply (Uniform.exV (fun a y=>y∈F (q a∘some) ∧ dist (z a) y<q a none) ?_).congr
  · exact fun _=>mem_thickening_iff.symm
  exact (evalFormat h (fun i=>old (hq (some i)) d) (freshV false _ d)).conj
    (norm_dist_form (fun i=>old (hz i) d) (freshV false _ d) (old (hq none) d))

theorem Banked.closedCut [Fintype I] {F:A→Set (Space d)} (h:Banked F)
    {D:(I→ℝ)→Set (Space d)} (hd:Format false D) (dc:∀q,IsClosed (D q)) (p:A→I→ℝ) : Banked (fun a=>F a∩D (p a)) := by
  obtain ⟨k,C,H⟩:=h
  let Y:=((Option (Fin k)→ℝ)×(I→ℝ))×ℝ
  let B:=fun v:Y=>C.set v.1.1∩thickening v.2 (D v.1.2)
  have rb:Raw B:=(C.raw.reparam (fun v:Y=>v.1.1)).inter (Raw.algebraic (tubeForm hd) (fun v:Y=>Option.elim' v.2 v.1.2))
  apply rb.flatten;intro a
  have o:=(H a).cut (dc (p a))
  obtain ⟨q,Z,b,cp,lim,mono,eq⟩:=o
  exact ⟨fun i j=>(((q i j).1,p a),(q i j).2),Z,b,cp,lim,mono,eq⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
