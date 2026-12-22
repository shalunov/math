module
public import StrictActiveProduct16
public import WeightedCrossingPair15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14
variable {n a k s:ℕ} {W:Set (Point (n+a))}
def BlockProduct (W:Set (Point (n+a))):Prop:=∀z:Vec n,∀u:Vec a,(0,Fin.append z u)∈W ↔ (0,z)∈residualSupport W ∧Torus u
theorem residual_closed (cw:ClosedG W):ClosedG (residualSupport (n:=n) W):=by
  constructor
  · intro p hp i;have nz:=cw.1 _ hp.2 (i.castAdd a);simpa using nz
  intro p tor test
  have z:p.1=0:=by funext i;exact test _ (Poly.x (Sum.inl i:Coord n)) (fun q hq=>congrFun hq.1 i)
  refine ⟨z,cw.2 _ ?_ ?_⟩
  · intro i;cases i using Fin.addCases with
    | left j=>simpa using tor j
    | right j=>simp
  · intro f pf hz
    let up(v:Coord n→ℂ):Coord (n+a)→ℂ:=Sum.elim 0 (Fin.append (fun i=>v (.inr i)) (1:Vec a))
    apply test (fun v=>f (up v)) (pf.comp up ?_)
    · intro q hq;exact hz _ hq.2
    · intro i;cases i with
      | inl i=>exact .c (0:ℂ)
      | inr i=>cases i using Fin.addCases with
        | left j=>change Poly (fun v:Coord n→ℂ=>Fin.append (fun i=>v (.inr i)) (1:Vec a) (j.castAdd a));simpa using Poly.x (Sum.inr j:Coord n)
        | right j=>change Poly (fun v:Coord n→ℂ=>Fin.append (fun i=>v (.inr i)) (1:Vec a) (Fin.natAdd n j));simp;exact .c _
def leftBlock (v:Fin (n+a)→α):Fin n→α:=fun i=>v (i.castAdd a)
def rightBlock (v:Fin (n+a)→α):Fin a→α:=fun i=>v (Fin.natAdd n i)
theorem residual_trop (fix:∀p∈W,p.1=0) (prod:BlockProduct W) {w:Space (n+a)} (hw:w∈Trop W):
    leftBlock w∈Trop (residualSupport (a:=a) W):=by
  classical
  intro h R ri c ci van i
  let A(j:Fin h):Row (n+a):=Fin.append (R j) 0
  have inj:Function.Injective A:=by
    intro i j e;apply ri;funext k;simpa [A] using congrFun e (k.castAdd a)
  have rel:∀p∈W,∑j,c j*chi (A j) p.2=0:=by
    intro p hp
    have ep:Fin.append (leftBlock p.2) (rightBlock p.2)=p.2:=Fin.append_castAdd_natAdd
    have inW:(0,Fin.append (leftBlock p.2) (rightBlock p.2))∈W:=by simpa [ep,←fix p hp] using hp
    have res:=((prod _ _).mp inW).1
    have val:=van _ res
    simpa [chi,A,Fin.prod_univ_add,leftBlock] using val
  obtain ⟨j,ne,le⟩:=hw h A inj c ci rel i
  exact ⟨j,ne,by simpa [wt,A,Fin.sum_univ_add,leftBlock] using le⟩
end EAC.ResultI.Phase15
end
