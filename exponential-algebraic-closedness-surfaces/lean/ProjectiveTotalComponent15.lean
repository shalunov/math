module
public import ProjectiveChartUpstairs15
@[expose] public section
noncomputable section
open Set Topology TopologicalSpace
namespace EAC.ResultI.Pivot15
open StrictInitial
variable {n m:ℕ} {V:Set (Point n)} {D:Set (Vec n)}
theorem polynomial_continuous (f:ZVec n→ZVec m) (hf:∀i,Poly (fun x=>f x i)) :
    Continuous (X:=ZVec n) (Y:=ZVec m) f := by
  apply continuous_iff_isClosed.mpr;intro S cl
  apply (closed_iff ((f:ZVec n→ZVec m) ⁻¹' S)).mpr
  intro x hx;apply (closed_iff S).mp cl
  intro g hg gn;exact hx (g∘f) (hg.comp f hf) (fun z hz=>gn _ hz)

def totalChart (V:Set (Point n)) (a:Fin n):Set (ZVec (n+1)) :=
 {w|deform (w 0) (Fin.tail w)∈zHull (affineChart V a)}
def infinityDivisor (V:Set (Point n)) (a:Fin n):Set (totalChart V a):={w|w.val 0=0}

def zd (z:ZVec (n+1)):ZVec n:=Fin.tail z
def zu (z:ZVec n):ZVec (n+1):=Fin.cons (α:=fun _=>ℂ) 0 z
theorem coord_tail : Continuous (@zd n):=
  polynomial_continuous _ (fun i=>Poly.x i.succ)
theorem coord_cons : Continuous (@zu n):=by
  apply polynomial_continuous;intro i;cases i using Fin.cases with
  | zero=>exact Poly.c 0
  | succ j=>exact Poly.x j

def originSection (V:Set (Point n)) (a:Fin n) (z:boundarySpace V a):totalChart V a :=
  ⟨zu z.val,by
    have tail:zd (zu z.val)=z.val:=@Fin.tail_cons (n:=n) (α:=fun _=>ℂ) 0 (z.val:Vec n)
    change deform 0 (zd (zu z.val))∈zHull _;rw [tail];exact z.prop⟩
theorem origin_cont (V:Set (Point n)) (a:Fin n):Continuous (originSection V a):=by
  have b:Continuous (Subtype.val:boundarySpace V a→ZVec n):=continuous_subtype_val
  exact (coord_cons.comp b).subtype_mk _

def boundaryHomeo (V:Set (Point n)) (a:Fin n):infinityDivisor V a ≃ₜ boundarySpace V a where
  toFun w:=⟨Fin.tail w.1.val,by
    have h:=w.1.prop;change deform _ _∈zHull _ at h
    change deform 0 (Fin.tail w.1.val)∈zHull _;rwa [show w.1.val 0=0 from w.prop] at h⟩
  invFun z:=⟨originSection V a z,rfl⟩
  left_inv w:=by
    apply Subtype.ext;apply Subtype.ext;funext i;cases i using Fin.cases with
    | zero=>exact w.prop.symm
    | succ i=>rfl
  right_inv z:=by apply Subtype.ext;funext i;rfl
  continuous_toFun:=by
    have a:Continuous (Subtype.val:totalChart V a→ZVec (n+1)):=continuous_subtype_val
    exact ((coord_tail.comp a).comp continuous_subtype_val).subtype_mk _
  continuous_invFun:=(origin_cont V a).subtype_mk _

/-- From the modification of the entire affine projective chart (not a
postulated dominating divisor), restrict to its true divisor s=0 and extract
a genuine irreducible component dominating the selected D. -/
theorem total_component_above {X:Type} [TopologicalSpace X] [NoetherianSpace X] (h:InitialComponent V D)
    (a:Fin n) (some:∃x∈D,x a≠0) {f:X→totalChart V a} (hf:Continuous f)
    (closed:IsClosedMap f) (dom:DenseRange f) :
    let Z:=infinityDivisor V a
    ∃C∈irreducibleComponents (f ⁻¹' Z),(boundaryHomeo V a ∘ Z.restrictPreimage f) '' C=chartPiece V a D := by
  let Z:=infinityDivisor V a
  let φ:=boundaryHomeo V a
  have cl:IsClosed (range f):=by simpa using closed univ isClosed_univ
  have sur:Function.Surjective f:=range_eq_univ.mp (cl.closure_eq ▸ dom.closure_eq)
  have sr:Function.Surjective (Z.restrictPreimage f):=by
    rintro ⟨y,hy⟩;obtain ⟨x,rfl⟩:=sur y;exact ⟨⟨x,hy⟩,rfl⟩
  exact covers_component (φ.continuous.comp hf.restrictPreimage) (φ.isClosedMap.comp (closed.restrictPreimage Z))
    (φ.surjective.comp sr) (piece_is_component h a some)
end EAC.ResultI.Pivot15
end
