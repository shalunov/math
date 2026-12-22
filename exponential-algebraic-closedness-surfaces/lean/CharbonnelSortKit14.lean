module
public import CharbonnelBands14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14
variable {P:Family} {n d k:ℕ}
structure SortKit (P:Family):Prop where
  ops:Ops P
  alg {d:ℕ} {A:Set (Space d)} : Format false (fun _:Fin 0→ℝ=>A) → P _ A
  cl {d:ℕ} {A:Set (Space d)} : P _ A → P _ (closure A)
  envelope {d:ℕ} {A:Set (Space d)} : P _ A→∃D:Set (Space d),P _ D ∧ IsClosed D ∧ IsNowhereDense D ∧ frontier A⊆D
  cap {n:ℕ} {D:Set (Space (n+1))}:P _ D→∃K,∀x:Space n,PieceCover K {t:ℝ|Local.put t x∈D}

def finMeet (A:Fin k→Set (Space d)) : Set (Space d):={x|∀i,x∈A i}
theorem pos_meet (H:Ops P) {A:Fin k→Set (Space d)} (pos:∀i,P _ (A i)):P _ (finMeet A):=by
 induction k with
 | zero=>
   have e:finMeet A=univ:=by ext;simp [finMeet]
   rw [e];apply H.full
 | succ k ih=>
   have e:finMeet A=A 0∩finMeet (fun i=>A i.succ):=by ext;simp [finMeet,Fin.forall_fin_succ]
   rw [e];exact H.inter (pos _) (ih fun _=>pos _)

def tupleTest (D:Set (Space (n+1))) (π:Fin n→Fin d) (R:Space d→Space k→Prop):Set (Space d):=
 {z|∃w, (∀i:Fin k,Local.put (w i) (z∘π)∈D) ∧ R z w}
abbrev GoodTest (R:Space d→Space k→Prop):=∀{α:Type} {U:Set (α→ℂ)} {z:α→Space d} {w:α→Space k},
 V false U z→V false U w→Form false U (fun a=>R (z a) (w a))
theorem positive_test (H:SortKit P) {D:Set (Space (n+1))} (hD:P _ D) (π:Fin n→Fin d)
 {R:Space d→Space k→Prop} (hr:GoodTest R):P _ (tupleTest D π R):=by
 let a:=Fin.castAdd k (n:=d)
 let b:=Fin.natAdd d (m:=k)
 let α (i:Fin k):Fin (n+1)→Fin (d+k):=Fin.cases (b i) (fun j=>a (π j))
 let masks (i:Fin k):Set (Space (d+k)):=(fun v=>v∘α i) ⁻¹' D
 let F:Set (Space (d+k)):={v|R (v∘a) (v∘b)}
 have pF:P _ F:=by
   apply H.alg;apply format_of;intro β U q v hq hv
   exact hr (fun i=>hv (a i)) (fun i=>hv (b i))
 have eq:tupleTest D π R=(fun v:Space (d+k)=>v∘a) '' (finMeet masks∩F):=by
   ext z;constructor
   · rintro ⟨w,hw,p⟩
     let v:=Fin.append z w
     have va:v∘a=z:=by funext i;exact Fin.append_left .. 
     have vb:v∘b=w:=by funext i;exact Fin.append_right ..
     refine ⟨v,⟨fun i=>?_,show R (v∘a) (v∘b) from va ▸ vb ▸ p⟩,va⟩
     change v∘α i∈D
     have e:v∘α i=Local.put (w i) (z∘π):=by funext j;cases j using Fin.cases <;> simp [v,α,a,b,Local.put]
     rw [e];exact hw i
   rintro ⟨v,⟨h,Fh⟩,rfl⟩;refine ⟨v∘b,fun i=>?_,Fh⟩
   have e:Local.put ((v∘b) i) ((v∘a)∘π)=v∘α i:=by funext j;cases j using Fin.cases <;> rfl
   rw [e];exact h i
 rw [eq];exact H.ops.image a (H.ops.inter (pos_meet H.ops (fun i=>H.ops.pre (α i) hD)) pF)

theorem constF {α:Type} {U:Set (α→ℂ)} (t:Prop):Form false U (fun _=>t):=by
 classical
 by_cases h:t
 · exact (Uniform.eq (Uniform.c 0) (Uniform.c 0)).congr (fun _=>by simp [h])
 exact (Uniform.eq (Uniform.c 0) (Uniform.c 0)).neg.congr (fun _=>by simp [h])
theorem monoF {α:Type} {U:Set (α→ℂ)} {w:α→Space k} (h:V false U w):
 Form false U (fun x=>StrictMono (w x)):=by
 let Q (x:α):=∀i j:Fin k,i<j→w x i<w x j
 have hq:Form false U Q:=Form.all _ (fun i=>Form.all _ (fun j=>Uniform.imp (constF (i<j)) (Uniform.lt (h i) (h j))))
 exact hq.congr (fun _=>⟨fun a _ _ e=>a _ _ e,fun a _ _ e=>a e⟩)

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
end
