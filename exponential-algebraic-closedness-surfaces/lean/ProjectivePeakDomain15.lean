module
public import ProjectiveTotalComponent15
public import ProjectiveSectionPrime15
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Pivot15
open Return14 StrictInitial
variable {n:ℕ} {V:Set (Point n)} {D:Set (Vec n)}
def pack (w:Option (Fin n)→ℂ):Vec (n+1):=Fin.cons (w none) (fun i=>w (Option.some i))
def unpack (x:Vec (n+1)):Option (Fin n)→ℂ:=deform (x 0) (Fin.tail x)
theorem pack_unpack (x:Vec (n+1)):pack (unpack x)=x:=by
  funext j;cases j using Fin.cases <;>rfl
theorem unpack_pack (w:Option (Fin n)→ℂ):unpack (pack w)=w:=by
  funext j;cases j <;>rfl
theorem pack_poly (j:Fin (n+1)):Poly (fun w:Option (Fin n)→ℂ=>pack w j):=by
  cases j using Fin.cases with | zero=>exact Poly.x none | succ j=>exact Poly.x (Option.some j)
theorem unpack_poly (j:Option (Fin n)):Poly (fun x:Vec (n+1)=>unpack x j):=by
  cases j with | none=>exact Poly.x 0 | some j=>exact Poly.x j.succ
theorem total_hull (V:Set (Point n)) (a:Fin n):totalChart V a=hull (pack '' affineChart V a):=by
  ext x;constructor
  · intro hx f pf van
    have H:=hx (f∘pack) (pf.comp _ pack_poly) (fun w mem=>van _ ⟨w,mem,rfl⟩)
    exact (congrArg f (pack_unpack (x:Vec (n+1)))).symm.trans H
  intro hx f pf van
  exact hx (f∘unpack) (pf.comp _ unpack_poly) (by rintro _ ⟨w,hw,rfl⟩;simpa [unpack_pack] using van w hw)
theorem additive_prime (hv:Irred V):ClosedPrime (addClosure V):=by
  have eq:addClosure V=hull (Prod.fst '' V):=by
    ext z;constructor
    · intro h f pf van;exact h f pf (fun p hp=>van _ ⟨p,hp,rfl⟩)
    intro h f pf van;exact h f pf (by rintro _ ⟨p,hp,rfl⟩;exact van p hp)
  rw [eq];apply hull_prime (hv.1.image Prod.fst)
  intro f g pf pg van
  let e:= fun x:Coord n→ℂ=>fun j=>x (Sum.inl j)
  have h:=hv.2 (f∘e) (g∘e) (pf.comp _ (fun i=>Poly.x (Sum.inl (β:=Fin n) i))) (pg.comp _ (fun i=>Poly.x (Sum.inl (β:=Fin n) i)))
    (fun p hp=>van _ ⟨p,hp,rfl⟩)
  exact h.imp (fun q _ ⟨p,hp,e⟩=>e ▸ q p hp) (fun q _ ⟨p,hp,e⟩=>e ▸ q p hp)
theorem pivot_affine_nonempty (h:InitialComponent V D) (a:Fin n) (some:∃x∈D,x a≠0):
    ∃x∈addClosure V,x a≠0:=by
  obtain ⟨sb,pr,_,_⟩:=component h a some
  obtain ⟨y,hy⟩:=pr.1
  by_contra! no
  have bad:=sb hy (fun _=>1) (Poly.c 1) (by rintro _ ⟨x,mem,nx,rfl⟩;exact (nx (no x mem)).elim)
  exact one_ne_zero bad

def physical (a:Fin n) (x:Vec n):Vec (n+1):=pack (deform (x a)⁻¹ (normalize a x))
theorem physical_eq (a:Fin n) (x:Vec n):physical a x=normalize a.succ (Fin.cons 1 x):=by
  funext j;cases j using Fin.cases with
  | zero=>change (x a)⁻¹=1/x a;simp
  | succ i=>rfl
theorem num_physical (a:Fin n) {f:Vec (n+1)→ℂ} (hf:Poly f):
    ∃k:ℕ,∃g:Vec n→ℂ,Poly g ∧ ∀x,x a≠0→g x=(x a)^k*f (physical a x):=by
  obtain ⟨k,G,pG,eq⟩:=clear_pivot a.succ hf
  let hi (x:Vec n):Vec (n+1):=Fin.cons 1 x
  have ph (j:Fin (n+1)):Poly (fun x=>hi x j):=by
    cases j using Fin.cases with | zero=>exact Poly.c 1 | succ j=>exact Poly.x j
  exact ⟨k,G∘hi,pG.comp _ ph,fun x hx=>by rw [physical_eq];exact eq (hi x) hx⟩
theorem physical_prime (hv:Irred V) (h:InitialComponent V D) (a:Fin n) (some:∃x∈D,x a≠0):
    ClosedPrime (totalChart V a) ∧ variableAt (totalChart V a) 0≠0:=by
  let openX:=fun x:Vec n=>x∈addClosure V ∧ x a≠0
  have ne:=pivot_affine_nonempty h a some
  have H:=additive_prime hv
  have image:pack '' affineChart V a = physical a '' {x|openX x}:=by
    ext z;constructor
    · rintro ⟨w,⟨x,mem,nx,rfl⟩,rfl⟩;exact ⟨x,⟨mem,nx⟩,rfl⟩
    rintro ⟨x,⟨mem,nx⟩,rfl⟩;exact ⟨_,⟨x,mem,nx,rfl⟩,rfl⟩
  obtain ⟨x,hx,nx⟩:=ne
  have hit:physical a x∈totalChart V a:=(total_hull V a).symm ▸
    subset_hull _ (image.symm ▸ (show physical a x∈physical a '' {x|openX x} from ⟨x,⟨hx,nx⟩,rfl⟩))
  refine ⟨?_,fun eq=>inv_ne_zero nx ?_⟩
  · rw [total_hull,image];apply hull_prime (A:=physical a '' {x|openX x}) ⟨physical a x,⟨x,⟨hx,nx⟩,rfl⟩⟩
    intro f g pf pg van
    obtain ⟨k,F,pF,eF⟩:=num_physical a pf;obtain ⟨l,G,pG,eG⟩:=num_physical a pg
    have van':=dense_pivot H a ⟨x,hx,nx⟩ (pF.mul pG) (fun z hz nz=>by
      change F z*G z=0;rw [eF z nz,eG z nz];linear_combination ((z a)^k*(z a)^l)*van _ ⟨z,⟨hz,nz⟩,rfl⟩)
    have extract {f:Vec (n+1)→ℂ} {F:Vec n→ℂ} {k:ℕ} (eq:∀x:Vec n,x a≠0→F x=(x a)^k*f (physical a x))
        (zero:∀x∈addClosure V,F x=0):∀z∈physical a '' {x|openX x},f z=0:=by
      rintro _ ⟨z,⟨mem,nz⟩,rfl⟩;exact (mul_eq_zero.mp ((eq z nz).symm.trans (zero z mem))).resolve_left (pow_ne_zero _ nz)
    exact (H.2.2 F G pF pG van').imp (extract eF) (extract eG)
  · exact (atPoint_var (totalChart V a) (physical a x) hit 0).symm.trans ((congrArg (atPoint _ _ hit) eq).trans (map_zero _))
end EAC.ResultI.Pivot15
end
