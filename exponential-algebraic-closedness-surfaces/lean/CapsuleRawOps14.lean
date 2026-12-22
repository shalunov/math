module
public import CapsuleRaw14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14 Uniform.SurfaceCount Charbonnel
variable {A B I:Type} {d n m w:ℕ}
def glue (b:Bool) (P Q:Prop):Prop:=if b then P∨Q else P∧Q

theorem Raw.combine {F:A→Set (Space n)} {G:A→Set (Space m)} (hF:Raw F) (hG:Raw G)
    (b:Bool) (s:Fin n→Fin d) (t:Fin m→Fin d) :
    Raw (fun a=>{z|glue b (z∘s∈F a) (z∘t∈G a)}) := by
  obtain ⟨k,w1,m1,e1,j1,R1,H1,p1,hr1⟩:=hF
  obtain ⟨l,w2,m2,e2,j2,R2,H2,p2,hr2⟩:=hG
  let W:=w1+w2
  let M:=m1+m2
  let e:=Fin.append e1 e2
  let j:Fin M→Fin W:=Fin.append (fun i=>(j1 i).castAdd w2) (fun i=>(j2 i).natAdd w1)
  let lft (v:Space (W+M)):=Fin.append (fun i:Fin w1=>v ((i.castAdd w2).castAdd M)) (fun i:Fin m1=>v ((i.castAdd m2).natAdd W))
  let rgt (v:Space (W+M)):=Fin.append (fun i:Fin w2=>v ((i.natAdd w1).castAdd M)) (fun i:Fin m2=>v ((i.natAdd m1).natAdd W))
  let C:=fun (q:Fin k⊕Fin l→ℝ) (v:Space (W+M)) (z:Space d)=>
    glue b (R1 (q∘Sum.inl) (lft v) (z∘s)) (R2 (q∘Sum.inr) (rgt v) (z∘t))
  have hC:Semirel C:=by
    intro α U q x y hq hx hy
    have h1:=H1 (fun i=>hq (.inl i)) (vappend (fun i=>hx ((i.castAdd w2).castAdd M)) (fun i=>hx ((i.castAdd m2).natAdd W))) (fun i=>hy (s i))
    have h2:=H2 (fun i=>hq (.inr i)) (vappend (fun i=>hx ((i.natAdd w1).castAdd M)) (fun i=>hx ((i.natAdd m1).natAdd W))) (fun i=>hy (t i))
    cases b
    · exact h1.conj h2
    exact (h1.neg.conj h2.neg).neg.congr (fun _=>by simp [C,glue,lft,rgt];tauto)
  have H:=Raw.of_leaf e j hC (fun a=>Sum.elim (p1 a) (p2 a))
  have leq (u:Space W):lft (lift e j u)=lift e1 j1 (u∘Fin.castAdd w2):=by
    funext i;cases i using Fin.addCases <;> simp [lft,lift,j,e]
  have req (u:Space W):rgt (lift e j u)=lift e2 j2 (u∘Fin.natAdd w1):=by
    funext i;cases i using Fin.addCases <;> simp [rgt,lift,j,e]
  convert! H using 1
  funext a;ext z;simp only [mem_ofPred_eq,C,leq,req,hr1,hr2]
  have eqL:(Sum.elim (p1 a) (p2 a))∘Sum.inl=p1 a:=rfl
  have eqR:(Sum.elim (p1 a) (p2 a))∘Sum.inr=p2 a:=rfl
  rw [eqL,eqR]
  have pair (u:Space w1) (v:Space w2) : Fin.append u v∘Fin.castAdd w2=u ∧ Fin.append u v∘Fin.natAdd w1=v := by
    exact ⟨funext (fun i=>Fin.append_left _ _ _),funext (fun i=>Fin.append_right _ _ _)⟩
  cases b
  · change (_∧_)↔∃u,_∧_
    constructor
    · rintro ⟨⟨u,hu⟩,v,hv⟩;exact ⟨Fin.append u v,(pair u v).1.symm ▸ hu,(pair u v).2.symm ▸ hv⟩
    rintro ⟨u,hu,hv⟩;exact ⟨⟨_,hu⟩,_,hv⟩
  change (_∨_)↔∃u,_∨_
  constructor
  · rintro (⟨u,hu⟩|⟨v,hv⟩)
    · exact ⟨Fin.append u 0,Or.inl ((pair u 0).1.symm ▸ hu)⟩
    exact ⟨Fin.append 0 v,Or.inr ((pair 0 v).2.symm ▸ hv)⟩
  rintro ⟨u,hu|hv⟩
  · exact Or.inl ⟨_,hu⟩
  exact Or.inr ⟨_,hv⟩

theorem Raw.union {F G:A→Set (Space d)} (a:Raw F) (b:Raw G) : Raw (fun q=>F q∪G q) := by
  exact a.combine b true id id

theorem Raw.rel [Fintype I] {F:A→Set (Space n)} (h:Raw F)
    {R:(I→ℝ)→Space n→Space d→Prop} (H:Semirel R) (p:A→I→ℝ) : Raw (fun a=>relImage R (p a) (F a)) := by
  obtain ⟨k,w,m,e,j,L,hL,c,hc⟩:=h
  let C:=fun (q:Fin k⊕I→ℝ) (u:Space (w+m)) (z:Space d)=>∃x,L (q∘Sum.inl) u x ∧ R (q∘Sum.inr) x z
  have hC:Semirel C:=by
    intro α U q x y hq hx hy
    apply Uniform.exV
    exact (hL (fun i=>old (hq (.inl i)) n) (fun i=>old (hx i) n) (freshV false _ n)).conj
      (H (fun i=>old (hq (.inr i)) n) (freshV false _ n) (fun i=>old (hy i) n))
  have a:=Raw.of_leaf e j hC (fun a=>Sum.elim (c a) (p a))
  convert! a using 1
  funext v;ext z
  change (∃x,x∈F v ∧ R (p v) x z)↔∃u x,L (c v) (lift e j u) x ∧ R (p v) x z
  constructor
  · rintro ⟨x,hx,rx⟩;obtain ⟨u,hu⟩:=(hc v x).mp hx;exact ⟨u,x,hu,rx⟩
  rintro ⟨u,x,hx,rx⟩;exact ⟨x,(hc v x).mpr ⟨u,hx⟩,rx⟩

theorem Raw.algebraic [Fintype I] {D:(I→ℝ)→Set (Space d)} (h:Format false D) (p:A→I→ℝ) : Raw (D∘p) := by
  let e:Fin 0→Bool:=Fin.elim0
  let j:Fin 0→Fin 0:=id
  let R:=fun (q:I→ℝ) (_:Space (0+0)) (z:Space d)=>z∈D q
  have H:Semirel R:=fun hq _ hz=>evalFormat h hq hz
  have a:=Raw.of_leaf e j H p
  convert! a using 1;funext t;ext z;simp [R]
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
