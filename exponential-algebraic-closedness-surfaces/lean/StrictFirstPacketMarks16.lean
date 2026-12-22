module
public import StrictFirstSliceCost16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Block16 Wronskian16 Count.HP.Path.Relative.Slab
variable {n k:ℕ}{V:Set (Point n)}(w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime]
theorem finite_packet {m N:ℕ}(P:LaurentRing (Jfield V) k)(X C:Fin N→LaurentRing (Jfield V) k)
    (B:Rows k n)(off:Row k)(extra h g:Ring w)(marks:Fin m→Ring w×Ring w):
    ∃pol:Finset (Ring w),∃rows:Finset (Row k),extra∈pol ∧ h∈pol ∧ g∈pol ∧ off∈rows ∧
    (∀i,(marks i).1∈pol ∧ (marks i).2∈pol) ∧ ∀{c z s S D}(weights:∀r∈rows,‖phase w c z B r s‖≤S*D),
      (∀p∈pol,‖atom w c z p s‖≤exp D ∧(p≠0→exp (-D)≤‖atom w c z p s‖))→
      GoodTerm w c B z P s S D ∧ (∀i,GoodTerm w c B z (X i) s S D) ∧ ∀i,GoodTerm w c B z (C i) s S D:=by
  classical
  let Fs:Finset (LaurentRing (Jfield V) k):=insert P (Finset.univ.image X∪Finset.univ.image C)
  let rows:=insert off (Fs.biUnion fun f=>f.coeff.support)
  let pack(f:LaurentRing (Jfield V) k):Finset (Ring w):=f.coeff.support.biUnion (fun r=>{(Qread w (f.coeff r)).num,(Qread w (f.coeff r)).den})
  let pol:Finset (Ring w):={extra,h,g}∪((Finset.univ.image (fun i=>(marks i).1) ∪ Finset.univ.image (fun i=>(marks i).2))∪Fs.biUnion pack)
  refine ⟨pol,rows,by simp [pol],by simp [pol],by simp [pol],by simp [rows],?_,?_⟩
  · intro i;constructor
    · simp [pol,Finset.mem_union]
    · simp [pol,Finset.mem_union]
  · intro c z s S D weights upper
    have good(f)(hf:f∈Fs):GoodTerm w c B z f s S D:=by
      intro r hr;let p:=Qread w (f.coeff r)
      have rz:r∈rows:=Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨f,hf,hr⟩)
      have inc(q)(hq:q∈pack f):q∈pol:=Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f,hf,hq⟩))
      have num:p.num∈pack f:=Finset.mem_biUnion.mpr ⟨r,hr,by simp [p]⟩
      have den:p.den∈pack f:=Finset.mem_biUnion.mpr ⟨r,hr,by simp [p]⟩
      exact ⟨(upper _ (inc _ num)).1,(upper _ (inc _ den)).2 p.den_ne,weights r rz⟩
    exact ⟨good P (by simp [Fs]),fun i=>good (X i) (by simp [Fs]),fun i=>good (C i) (by simp [Fs])⟩
end EAC.ResultI.Weighted15.Leaf16.First
end


