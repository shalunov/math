module
public import ECCountProportionalGrid16
public import StrictPhysicalCode15
public import NativeChartInput14
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial Matrix
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP HP.Uniform StrictCone Return14 Toric16 Toric16.General16 Normal14
variable {n d:ℕ}
abbrev LogSlots (d n:ℕ):=(Fin d×Fin n)⊕(Fin d⊕Fin d)
def logSlice (W:Set (Point n))(a:Vec n)(x:LogSlots d n→ℝ):Set (Vec n):=
  {y|(a,y)∈W ∧∀j:Fin d,∑i:Fin n,(x (.inl (j,i)):ℂ)*Complex.log (y i)=
    (x (.inr (.inl j)):ℂ)+(x (.inr (.inr j)):ℂ)*Complex.I}
def readPart (i:Fin n⊕Fin n)(y:Vec n):ℝ:=i.elim (fun j=>(y j).re) (fun j=>(y j).im)
theorem logSlice_read (W:Set (Point n))(cl:ClosedG W)(a:Vec n)(i:Fin n⊕Fin n):
    Test true (I:=LogSlots d n) (fun x t=>∃y∈logSlice W a x,readPart i y=t):=by
  intro α U x t hx ht
  apply complex_ex
  let y(z:α×Point n):Vec n:=z.2.1
  have yf(k):Expr true (extra U n) (fun z=>y z k):=.var (.inr ⟨.inl k,rfl⟩)
  have xg(k):Expr true (extra U n) (fun z=>(x z.1 k:ℂ)):=ec_old (hx k) n
  have w:Form true (extra U n) (fun z=>(a,y z)∈W):=point_form cl (p:=fun z=>(a,y z)) (fun k=>by cases k with | inl k=>exact .const _ | inr k=>exact yf k)
  have f(j:Fin d):Form true (extra U n) (fun z=>∑k:Fin n,(x z.1 (.inl (j,k)):ℂ)*Complex.log (y z k)=
      (x z.1 (.inr (.inl j)):ℂ)+(x z.1 (.inr (.inr j)):ℂ)*Complex.I):=
    .eq (Expr.sum Finset.univ _ (fun k=>(xg _).mul ((yf k).log rfl)))
      ((xg _).add ((xg _).mul (.const _)))
  have test:Form true (extra U n) (fun z=>((readPart i (y z):ℝ):ℂ)=(t z.1:ℂ)):=by
    apply Form.eq _ (ec_old ht n);cases i with
    | inl j=>exact (yf j).re
    | inr j=>exact Local.Real14.expr_im (yf j)
  exact ((w.conj (Form.all _ f)).conj test).congr fun z=>and_congr_right fun _=>Complex.ofReal_inj

theorem uniform_log_multiplicity (W:Set (Point n))(cl:ClosedG W)(a:Vec n)(d:ℕ):
    ∃K:ℕ,∀x:LogSlots d n→ℝ,(logSlice W a x).Finite→Size (·∈logSlice W a x) K:=by
  classical
  choose b bound using fun i:Fin n⊕Fin n=>of_unary Path.native_unary (P:=fun x t=>∃y∈logSlice W a x,readPart i y=t) (logSlice_read (d:=d) W cl a i)
  refine ⟨∏i,b i,fun x fin s hs=>?_⟩
  let coord(i:Fin n⊕Fin n):Finset ℝ:=s.image (readPart i)
  have bound'(i:Fin n⊕Fin n):(coord i).card≤b i:=by
    let P:Set ℝ:={t|∃y∈logSlice W a x,readPart i y=t}
    have f:P.Finite:=fin.image (readPart i)
    have no:interior P=∅:=by
      by_contra ne;obtain ⟨l,u,lt,inc⟩:=Local.Real14.real_interval ne
      exact Ioo_infinite lt (f.subset inc)
    apply bound i x no;intro t ht
    obtain ⟨y,ys,rfl⟩:=Finset.mem_image.mp ht;exact ⟨_,hs _ ys,rfl⟩
  let encode(v:↥s)(i:Fin n⊕Fin n):↥(coord i):=⟨readPart i v,Finset.mem_image.mpr ⟨_,v.property,rfl⟩⟩
  have ie:Function.Injective encode:=by
    intro v w eq;apply Subtype.ext;funext j
    exact Complex.ext (congrArg Subtype.val (congrFun eq (.inl j))) (congrArg Subtype.val (congrFun eq (.inr j)))
  have bound0:=Fintype.card_le_of_injective _ ie
  simpa [Fintype.card_pi] using bound0.trans (show Fintype.card (∀i,↥(coord i))≤∏i,b i by
    simp only [Fintype.card_pi,Fintype.card_coe];exact Finset.prod_le_prod fun i _=>bound' i)
end EAC.ResultI.Phase15
end


