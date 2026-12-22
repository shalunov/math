module
public import StrictResidualToric16
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14
variable {n a k s:ℕ} {W:Set (Point (n+a))}
def productEmb (r:Fin k↪Fin n):Fin (k+a)↪Fin (n+a):=finSumFinEquiv.symm.toEmbedding.trans
    ((r.sumMap (Function.Embedding.refl (Fin a))).trans finSumFinEquiv.toEmbedding)
@[simp] theorem productEmb_left (r:Fin k↪Fin n) (i:Fin k):productEmb (a:=a) r (i.castAdd a)=(r i).castAdd a:=by
    simp [productEmb,Function.Embedding.sumMap]
@[simp] theorem productEmb_right (r:Fin k↪Fin n) (j:Fin a):productEmb (a:=a) r (Fin.natAdd k j)=Fin.natAdd n j:=by
    simp [productEmb,Function.Embedding.sumMap]
theorem append_tests {r:Fin k↪Fin n} {y:Vec n} {u:Vec a}: (fun j=>Fin.append y u (productEmb r j))=Fin.append (fun i=>y (r i)) u:=by
  funext j;cases j using Fin.addCases <;> simp
theorem product_dimension (prod:BlockProduct W) (lo:AtLeast (residualSupport (a:=a) W) Prod.snd k):
    AtLeast W Prod.snd (k+a):=by
  classical
  obtain ⟨r,dom⟩:=lo
  refine ⟨productEmb r,?_⟩
  intro f pf van t
  have first(u:Vec a)(tor:Torus u):∀x:Vec k,f (Fin.append x u)=0:=by
    apply dom (fun x=>f (Fin.append x u)) (pf.comp _ ?_)
    · intro p hp
      have h0:(0,p.2)∈residualSupport (a:=a) W:=(show p=(0,p.2) from Prod.ext hp.1 rfl) ▸ hp
      have hW:=(prod _ _).mpr ⟨h0,tor⟩
      simpa only [append_tests] using van _ hW
    · intro i;cases i using Fin.addCases with
      | left i=>simpa only [Fin.append_left] using (Poly.x i:Poly (fun x:Vec k=>x i))
      | right i=>simpa only [Fin.append_right] using (Poly.c (ι:=Fin k) (u i))
  have second(x:Vec k)(u:Vec a): f (Fin.append x u)=0:=by
    apply Weighted15.dominant_of_contains_torus (X:={v:Vec a|Torus v}) (f:=id) (fun y hy=>⟨y,hy,rfl⟩) (fun v=>f (Fin.append x v)) (pf.comp _ ?_) (fun p hp=>first p hp x) u
    intro i;cases i using Fin.addCases with
    | left i=>simpa only [Fin.append_left] using (Poly.c (ι:=Fin a) (x i))
    | right i=>simpa only [Fin.append_right] using (Poly.x i:Poly (fun v:Vec a=>v i))
  exact (show Fin.append (leftBlock (a:=a) t) (rightBlock (n:=k) t)=t from Fin.append_castAdd_natAdd) ▸ second (leftBlock t) (rightBlock t)
theorem residual_dimension (prod:BlockProduct W) (up:¬AtLeast W Prod.snd (s+a)):¬AtLeast (residualSupport W) Prod.snd s:=
  fun h=>up (product_dimension prod h)
end EAC.ResultI.Phase15
end
