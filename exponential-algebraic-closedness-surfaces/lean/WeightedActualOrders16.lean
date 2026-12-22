module
public import WeightedPerturbedFibre16
public import WeightedSmoothPhysicalFrame16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Phase15 EAC.ResultI.StrictCone
namespace Raw16
variable {p d n b N:ℕ}
def testFrame (F:Fin d→Vec (d+1)→ℂ)(i:Fin (d+1))(z:Vec (d+1)):Vec (d+1):=Fin.cons (z i) (fun j=>F j z)
def cap (N:ℕ)(H:Fin b→Fin n→ℤ)(c:Fin b→Fin p)(q:Vec p)(f:Vec (d+1)→Vec n)(z:Vec (d+1)):Prop:=
  ∀i,-Real.pi<(shift H c q (f z) i/N).im ∧ (shift H c q (f z) i/N).im≤Real.pi

structure SmoothSlice (f:Vec (d+1)→Vec n)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)(q:Vec p)
    (F:Fin d→MvPolynomial (Vars p (d+1) n b) ℂ)(G:MvPolynomial (Vars p (d+1) n b) ℂ)(x:Vec (d+1)) where
  ix:Fin (d+1)
  roots:∀j,value f H c a q x (F j)=0
  an:AnalyticAt ℂ (testFrame (fun j z=>value f H c a q z (F j)) ix) x
  rank:Function.Injective (fderiv ℂ (testFrame (fun j z=>value f H c a q z (F j)) ix) x)
  ghol:AnalyticAt ℂ (fun z=>value f H c a q z G) x

def OrderBoundOn (B:ℕ)(f:Vec (d+1)→Vec n)(N:ℕ)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)
    (F:Fin d→MvPolynomial (Vars p (d+1) n b) ℂ)(G:MvPolynomial (Vars p (d+1) n b) ℂ)(O:Set (Vec (d+1))):Prop:=
  ∀(q:Vec p)(I:Type)[Fintype I](x:I→Vec (d+1))(di:Function.Injective x)
    (inter:∀i,O∈𝓝 (x i))(bd:∀i,∀ᶠz in 𝓝 (x i),cap N H c q f z)
    (T:∀i,SmoothSlice f H c a q F G (x i)),
    ∃h:I→ℂ→Vec (d+1),(∀i,AnalyticAt ℂ (h i) (x i (T i).ix) ∧ h i (x i (T i).ix)=x i ∧
      ∀ᶠs in 𝓝 (x i (T i).ix),h i s (T i).ix=s ∧ ∀j,value f H c a q (h i s) (F j)=0) ∧
      ∀m:I→ℕ,(∀i,0<m i)→(∀i,analyticOrderAt (fun s=>value f H c a q (h i s) G) (x i (T i).ix)=(m i:ℕ∞))→
        ∑i,m i≤B

theorem order_on_chart (A:Set (Vec (d+1)×Vec n))(ac:ComplexCode A)(f:Vec (d+1)→Vec n)(O:Set (Vec (d+1)))
    (hit:∀z∈O,∀v,(z,v)∈A ↔ v=f z)(np:0<N)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)
    (F:Fin d→MvPolynomial (Vars p (d+1) n b) ℂ)(G:MvPolynomial (Vars p (d+1) n b) ℂ):
    ∃B,OrderBoundOn B f N H c a F G O:=by
  classical
  let R:=raw A N H (Fin.succ∘c) (Fin.succ∘a) (cutBundle F G)
  obtain ⟨B,bnd⟩:=smooth_orders (raw_coded A ac N H (Fin.succ∘c) (Fin.succ∘a) (cutBundle F G))
  refine ⟨B,?_⟩;intro q I inst x di inter bd T
  let old:=fun j z=>value f H c a q z (F j)
  let T':=fun i=>testFrame old (T i).ix
  let g:=fun z=>value f H c a q z G
  let ctr:=fun i=>x i (T i).ix
  choose h ha hc hl hu using (fun i=>implicit_chart (T' i) (x i) (T i).ix (T i).an (T i).rank (fun _=>rfl))
  have eqs(i)(z:Vec (d+1)):slice (T' i) (x i) z ↔ ∀j,old j z=0:=by
    change (fun j=>old j z)=(fun j=>old j (x i)) ↔ _
    constructor
    · intro e j;exact (congrFun e j).trans ((T i).roots j)
    · intro hh;funext j;exact (hh j).trans ((T i).roots j).symm
  refine ⟨h,fun i=>⟨ha i,hc i,(hl i).mono fun s hs=>⟨hs.1,(eqs i _).mp hs.2⟩⟩,?_⟩
  intro m pos ord
  let pa:=fun v:ℂ=>encode (Fin.cons v q)
  have act(i):∀ᶠz in 𝓝 (x i),∀v:ℂ,R (pa v) (encode z) ↔ z=h i (z (T i).ix) ∧ g z=v:=by
    filter_upwards [inter i,bd i,hu i] with z zo cap' hz v
    have e:=on_box f z (hit z zo) np H (Fin.succ∘c) (Fin.succ∘a) (cutBundle F G) (Fin.cons v q)
      (by simpa only [cap,shift,Fin.cons_succ,Function.comp_apply] using cap')
    exact e.trans ((perturbed ..).trans (and_congr ((eqs i z).symm.trans hz) Iff.rfl))
  apply bnd I m pos (fun i=>g ∘ h i) ctr (fun i=>(T i).ghol.comp_of_eq (ha i) (hc i)) ord (fun i=>encode ∘ h i) (fun i=>encode_cont.continuousAt.comp (ha i).continuousAt) _ (fun i v=>Phase15.decode v (T i).ix) (fun i=>(continuous_apply _).comp code_cont) _ pa
  · intro i
    have w:encode (h i (ctr i))=encode (x i):=congrArg encode (hc i)
    change ∀ᶠu in 𝓝 (encode (h i (ctr i))),∀ v, R (pa v) u ↔ u=encode (h i (Phase15.decode u (T i).ix)) ∧ g (h i (Phase15.decode u (T i).ix))=v
    rw [w]
    have conv:Tendsto (Phase15.decode (m:=d+1)) (𝓝 (encode (x i))) (𝓝 (x i)):=by simpa only [decoded] using (code_cont.continuousAt (x:=encode (x i))).tendsto
    filter_upwards [conv.eventually (act i)] with u hu v
    rw [encoded_decode] at hu
    rw [hu v]
    constructor
    · rintro ⟨eq,ev⟩;refine ⟨(encoded_decode u).symm.trans (congrArg encode eq),?_⟩;rwa [←eq]
    · rintro ⟨eq,ev⟩;have e:=congrArg Phase15.decode eq;rw [decoded] at e;exact ⟨e,e ▸ ev⟩
  · intro i j eq;apply di;have e:=congrArg Phase15.decode eq;simpa [ctr,hc,Function.comp_def] using e
  · intro i;simpa [Function.comp_def,decoded] using (hl i).mono (fun s hs=>hs.1)
end Raw16
end EACJensen16
end
