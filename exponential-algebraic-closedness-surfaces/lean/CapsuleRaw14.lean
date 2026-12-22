module
public import CapsuleNormalize14
public import CharbonnelGrammar14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14 Uniform.SurfaceCount Charbonnel
variable {A B I α:Type} {U:Set (α→ℂ)} {d n m w:ℕ}
def Raw (F:A→Set (Space d)) : Prop :=
  ∃k w m:ℕ,∃ (e:Fin m→Bool) (j:Fin m→Fin w) (R:Space k→Space (w+m)→Space d→Prop),
  Semirel R ∧ ∃p:A→Space k,∀a z,z∈F a ↔ ∃u:Space w,R (p a) (lift e j u) z

theorem vappend {x:α→Space n} {y:α→Space m} (hx:V false U x) (hy:V false U y) :
    V false U (fun a=>Fin.append (x a) (y a)) := by
  intro i;cases i using Fin.addCases with
  | left i=>simpa only [Fin.append_left] using hx i
  | right i=>simpa only [Fin.append_right] using hy i

theorem Raw.of_leaf [Fintype I] (e:Fin m→Bool) (j:Fin m→Fin w)
    {R:(I→ℝ)→Space (w+m)→Space d→Prop} (h:Semirel R) (p:A→I→ℝ) :
    Raw (fun a=>{z|∃u,R (p a) (lift e j u) z}) := by
  classical
  let ι:=Fintype.equivFin I
  refine ⟨_,_,_,e,j,(fun q=>R (q∘ι)),fun hq hx hy=>h (fun i=>hq (ι i)) hx hy,
    (fun a=>p a∘ι.symm),fun a z=>?_⟩
  simp only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id,mem_ofPred_eq]

theorem Capsule.raw [Fintype I] (C:Capsule I d) : Raw C.set := by
  let R:=fun (v:Option I→ℝ) (u:Space (C.width+C.arity)) (z:Space d)=>u∈C.guard v ∧ source u∘C.out=z
  have h:Semirel R:=by
    intro α U q x y hq hx hy
    exact (evalFormat C.format hq hx).conj ((Form.all _ (fun i=>Uniform.eq (hx ((C.out i).castAdd _)) (hy i))).congr (fun _=>funext_iff.symm))
  have H:=Raw.of_leaf C.tags C.axis h id
  convert! H using 1
  funext q;ext z;simp [Capsule.set,R,source_lift]

theorem Raw.reparam {F:A→Set (Space d)} (h:Raw F) (f:B→A) : Raw (F∘f) := by
  obtain ⟨k,w,m,e,j,R,H,p,hp⟩:=h;exact ⟨k,w,m,e,j,R,H,p∘f,fun b=>hp (f b)⟩

theorem Raw.compile {F:A→Set (Space d)} (h:Raw F) :
    ∃k,∃T:Capsule (Fin k) d,∃G:Space k→Set (Space d),Exhausts T G ∧ ∃p:A→Space k,F=G∘p := by
  obtain ⟨k,w,m,e,j,R,H,p,hp⟩:=h
  let axis:=fun i=>(j i).natAdd d
  let yr:=fun (v:Space ((d+w)+m)) (i:Fin d)=>v ((i.castAdd w).castAdd m)
  let old:=fun (v:Space ((d+w)+m))=>Fin.append (fun i:Fin w=>v ((i.natAdd d).castAdd m)) (fun i:Fin m=>v (i.natAdd (d+w)))
  let D:=fun (q:Space k)=>{v|R q (old v) (yr v)}
  have hD:Format false D:=by
    apply format_of;intro α U q x hq hx
    exact H hq (vappend (fun i=>hx ((i.natAdd d).castAdd m)) (fun i=>hx (i.natAdd (d+w)))) (fun i=>hx ((i.castAdd w).castAdd m))
  obtain ⟨T,ht⟩:=raw_capsule e axis hD (Fin.castAdd w)
  refine ⟨k,T,_,ht,p,?_⟩
  have oldeq (v:Space (d+w)):old (lift e axis v)=lift e j (v∘Fin.natAdd d):=by
    funext i;cases i using Fin.addCases <;> simp [old,lift,axis]
  have yeq (v:Space (d+w)):yr (lift e axis v)=v∘Fin.castAdd w:=by funext i;simp [yr,lift]
  funext a;ext z;rw [hp];constructor
  · rintro ⟨u,hu⟩
    let v:=Fin.append z u
    have hs:v∘Fin.castAdd w=z:=by ext i;exact Fin.append_left _ _ _
    have hs':v∘Fin.natAdd d=u:=by ext i;exact Fin.append_right _ _ _
    refine ⟨v,?_,hs⟩
    change R _ (old _) (yr _);rwa [oldeq,yeq,hs,hs']
  rintro ⟨v,hv,rfl⟩
  change R _ (old _) (yr _) at hv
  exact ⟨v∘Fin.natAdd d,by rwa [oldeq,yeq] at hv⟩

theorem Raw.banked {F:A→Set (Space d)} (h:Raw F) : Banked F := by
  obtain ⟨k,T,G,ex,p,rfl⟩:=h.compile;exact ⟨k,T,fun a=>ex.obtained (p a)⟩
theorem Raw.flatten {F:A→Set (Space d)} (h:Raw F) {S:B→Set (Space d)} (hs:∀b,Obtained F (S b)) :
    Banked S := by
  obtain ⟨k,T,G,ex,p,rfl⟩:=h.compile;exact ⟨k,T,fun b=>ex.flatten (hs b)⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
