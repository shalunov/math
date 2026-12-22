module
public import StrictInitialRays14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Pivot15
open StrictInitial
variable {ι:Type} {n:ℕ}
def normalize (a:ι) (x:ι→ℂ):ι→ℂ:=fun i=>x i/x a
theorem clear_pivot (a:ι) {f:(ι→ℂ)→ℂ} (hf:Poly f) :
    ∃k:ℕ,∃g:(ι→ℂ)→ℂ,Poly g ∧ ∀x,x a≠0→g x=(x a)^k*f (normalize a x) := by
  induction hf with
  | c c=>exact ⟨0,_,Poly.c c,by simp⟩
  | x i=>exact ⟨1,_,Poly.x i,fun x hx=>by simp [normalize,mul_div_cancel₀,mul_comm,hx]⟩
  | add _ _ ih ij=>
    obtain ⟨k,g,hg,eg⟩:=ih;obtain ⟨l,h,hh,eh⟩:=ij
    refine ⟨k+l,_,(((Poly.x a).pow l).mul hg).add (((Poly.x a).pow k).mul hh),?_⟩
    intro x nx;dsimp only;rw [eg x nx,eh x nx,pow_add];ring
  | mul _ _ ih ij=>
    obtain ⟨k,g,hg,eg⟩:=ih;obtain ⟨l,h,hh,eh⟩:=ij
    exact ⟨k+l,_,hg.mul hh,fun x nx=>by dsimp only;rw [eg x nx,eh x nx,pow_add];ring⟩

def zHull (S:Set (ι→ℂ)) : Set (ι→ℂ):={x|∀f,Poly f→(∀y∈S,f y=0)→f x=0}
def affineChart (V:Set (Point n)) (a:Fin n) : Set (Option (Fin n)→ℂ) :=
  {v|∃x∈addClosure V,x a≠0 ∧ v=deform (x a)⁻¹ (normalize a x)}
def boundaryChart (V:Set (Point n)) (a:Fin n) : Set (Vec n) :=
  {z|deform 0 z∈zHull (affineChart V a)}
theorem pivot_scaled (a:Fin n) (t:ℂ) (nt:t≠0) (x:Vec n) (nx:x a≠0):
    normalize (some a) (deform t (t • x))=deform (x a)⁻¹ (normalize a x):=by
  funext i;cases i <;> simp [normalize,deform,Pi.smul_apply,smul_eq_mul,nt,nx] <;> field_simp

/-- On the unit-pivot affine chart, the literal ordinary initial fibre is
exactly the infinity slice of the Zariski closure of the normalized additive image. -/
theorem infinity_iff {V:Set (Point n)} {z:Vec n} (a:Fin n) (one:z a=1) :
    z∈infinity V ↔ z∈boundaryChart V a := by
  constructor
  · intro hz f hf van
    obtain ⟨k,g,hg,eg⟩:=clear_pivot (some a) hf
    have eq:=hz (fun y=>y (some a)*g y) ((Poly.x _).mul hg) (by
      intro t nt p mem
      by_cases nx:p.1 a=0
      · simp [deform,nx]
      have ne:(deform t (t • p.1)) (some a)≠0:=mul_ne_zero nt nx
      have cha:deform (p.1 a)⁻¹ (normalize a p.1)∈affineChart V a:=
        ⟨p.1,fun _ _ h=>h _ mem,nx,rfl⟩
      rw [eg _ ne,pivot_scaled _ _ nt _ nx,van _ cha];ring)
    have nz:(deform 0 z) (some a)≠0:=by simpa [deform,one]
    have norm:normalize (some a) (deform 0 z)=deform 0 z:=by
      funext i;change _ / z a=_;rw [one,div_one]
    rw [eg _ nz,norm] at eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nz)).resolve_left (pow_ne_zero _ nz)
  intro hz f hf van
  apply hz f hf
  rintro y ⟨x,hx,nx,rfl⟩
  let t:=(x a)⁻¹
  have sc:normalize a x=t • x:=by funext i;change x i/x a=(x a)⁻¹*x i;rw [div_eq_inv_mul]
  rw [sc]
  apply hx (fun u=>f (deform t (t • u))) (hf.comp _ ?_)
  · exact van t (inv_ne_zero nx)
  intro i;cases i with
  | none=>exact Poly.c t
  | some i=>exact (Poly.c t).mul (Poly.x i)

theorem boundary_unit {V:Set (Point n)} {z:Vec n} {a:Fin n} (hz:z∈boundaryChart V a):z a=1:=by
  have h:=hz (fun v=>v (some a)-1) ((Poly.x _).sub (Poly.c 1)) (by
    rintro _ ⟨x,hx,nx,rfl⟩;simp [deform,normalize,nx])
  exact sub_eq_zero.mp h
theorem boundary_eq (V:Set (Point n)) (a:Fin n) : boundaryChart V a=chart (infinity V) a:=by
  ext z;constructor
  · intro h;have e:=boundary_unit h;exact ⟨(infinity_iff a e).mpr h,e⟩
  rintro ⟨h,e⟩;exact (infinity_iff a e).mp h
end EAC.ResultI.Pivot15
end
