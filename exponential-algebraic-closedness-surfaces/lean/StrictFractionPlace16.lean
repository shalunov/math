module
public import StrictFiniteKummer16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Toric16.Place
variable {K S:Type} [Field K] [Algebra ℂ K] [CommRing S] [Algebra ℂ S]
    (φ:S→ₐ[ℂ]K) (ω:S→ₐ[ℂ]ℂ)

def Rel (x:K) (y:ℂ):Prop:=∃a b:S,ω b≠0 ∧ x*φ b=φ a ∧ y*ω b=ω a
theorem rel_unique (inj:Function.Injective φ) {x:K} {y z:ℂ} (h1:Rel φ ω x y) (h2:Rel φ ω x z):y=z:=by
  obtain ⟨a,b,bn,p,q⟩:=h1;obtain ⟨c,d,dn,r,s⟩:=h2
  have id:a*d=c*b:=inj (by rw [map_mul,map_mul,←p,←r];ring)
  have h:=congrArg ω id;rw [map_mul,map_mul,←q,←s] at h
  apply mul_right_cancel₀ (mul_ne_zero bn dn)
  calc
    y*(ω b*ω d)=y*ω b*ω d:=by ring
    _=z*ω d*ω b:=h
    _=_:=by ring
theorem rel_orig (a:S):Rel φ ω (φ a) (ω a):=⟨a,1,by simp,by simp,by simp⟩
theorem rel_add {x u:K} {y v:ℂ} (p:Rel φ ω x y) (q:Rel φ ω u v):Rel φ ω (x+u) (y+v):=by
  obtain ⟨a,b,nb,hx,hy⟩:=p;obtain ⟨c,d,nd,hu,hv⟩:=q
  exact ⟨a*d+c*b,b*d,by simpa using mul_ne_zero nb nd,by simp only [map_mul,map_add,←hx,←hu];ring,
    by simp only [map_mul,map_add,←hy,←hv];ring⟩
theorem rel_mul {x u:K} {y v:ℂ} (p:Rel φ ω x y) (q:Rel φ ω u v):Rel φ ω (x*u) (y*v):=by
  obtain ⟨a,b,nb,hx,hy⟩:=p;obtain ⟨c,d,nd,hu,hv⟩:=q
  exact ⟨a*c,b*d,by simpa using mul_ne_zero nb nd,by simp only [map_mul,←hx,←hu];ring,
    by simp only [map_mul,←hy,←hv];ring⟩

def domain:Subalgebra ℂ K where
  carrier:={x|∃y,Rel φ ω x y}
  zero_mem':=⟨0,by simpa using rel_orig φ ω 0⟩
  one_mem':=⟨1,by simpa using rel_orig φ ω 1⟩
  add_mem':=fun ⟨a,ha⟩ ⟨b,hb⟩=>⟨a+b,rel_add φ ω ha hb⟩
  mul_mem':=fun ⟨a,ha⟩ ⟨b,hb⟩=>⟨a*b,rel_mul φ ω ha hb⟩
  algebraMap_mem' c:=⟨c,by simpa using rel_orig φ ω (algebraMap ℂ S c)⟩
def value (a:domain φ ω):ℂ:=a.2.choose
theorem value_rel (a:domain φ ω):Rel φ ω a.val (value φ ω a):=a.2.choose_spec
def lift (inj:Function.Injective φ):domain φ ω→ₐ[ℂ]ℂ where
  toFun:=value φ ω
  map_one':=rel_unique φ ω inj (value_rel φ ω 1) (by simpa using rel_orig φ ω 1)
  map_zero':=rel_unique φ ω inj (value_rel φ ω 0) (by simpa using rel_orig φ ω 0)
  map_add' a b:=rel_unique φ ω inj (value_rel φ ω (a+b)) (rel_add φ ω (value_rel φ ω a) (value_rel φ ω b))
  map_mul' a b:=rel_unique φ ω inj (value_rel φ ω (a*b)) (rel_mul φ ω (value_rel φ ω a) (value_rel φ ω b))
  commutes' c:=rel_unique φ ω inj (value_rel φ ω (algebraMap ℂ _ c)) (by simpa using rel_orig φ ω (algebraMap ℂ S c))
theorem computed (inj:Function.Injective φ) {a:K} {v:ℂ} (hv:Rel φ ω a v):
    ∃ha:a∈domain φ ω,lift φ ω inj ⟨a,ha⟩=v:=
  ⟨⟨v,hv⟩,rel_unique φ ω inj (value_rel φ ω _) hv⟩

end EAC.ResultI.Toric16.Place
end
