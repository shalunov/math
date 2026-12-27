import AbsolutePrincipal824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
variable {p f : M.obj}
theorem on_cone {P Q : M.obj → Prop} (b : M.obj)
    (e : ∀ x, real M x → (P x ↔ Q x)) :
    (∀ x, real M x → tle M b x → P x) ↔ (∀ x, real M x → tle M b x → Q x) :=
  ⟨fun a x rx t => (e x rx).mp (a x rx t),fun a x rx t => (e x rx).mpr (a x rx t)⟩

include h
theorem function_step (mf : represented M p f) : functionStep M p f := by
  obtain ⟨D,j,a,z,ca,w,b,k,u,v,_,_,l,_,_,_,_,_,_⟩ := real_code_inner_model h mf.2.1
  have wo (X) : ∃ L, wellOrder D X L := by
    obtain ⟨L,m,_⟩ := l X
    exact ⟨L,m⟩
  have mf' : represented M (j.i a) f := w.symm ▸ mf
  obtain ⟨g,r,e⟩ := (internal_transfer j).2.2.2.2 _ ca |>.2.2 f mf'
  obtain ⟨q,cq,pr⟩ := principal_absolute j.inside ca
  obtain ⟨t,s⟩ := inner_step j z.2 wo cq
  have out := pr j mf'
  have inn : ∀ x y, real D x → real D y → (I D q x y ↔ tle D y (D.app g x)) :=
    pr (Degree.same j.inside) r
  have diag (d) (rd : real D d) :
      (∀ x, real M x → tle M (j.i d) x → tle M x (M.app f x)) ↔
        ∀ x, real D x → tle D d x → tle D x (D.app g x) :=
    (on_cone _ (fun x rx => out x x rx rx)).symm.trans ((diagonal_cone j cq rd).trans
      (on_cone _ (fun x rx => inn x x rx rx)))
  refine ⟨D,j,a,g,q,t,z,ca,w,b,k,u,v,r,(Word.allBasic_iff j.inside g).mpr ((codedMap_iff _).mpr ⟨a,r⟩),
    fun x rx => (e x rx).1,cq,pr,s,out,inn,?_,diag,?_⟩
  · intro d y rd ry
    have om := fun x rx => out x _ rx ((j.real_iff _).mpr ry)
    have im := fun x rx => inn x y rx ry
    exact ⟨(on_cone _ om).symm.trans ((section_cone j cq rd ry).trans (on_cone _ im)),
      (on_cone _ (fun x rx => not_congr (om x rx))).symm.trans
        ((negative_cone j cq rd ry).trans (on_cone _ (fun x rx => not_congr (im x rx))))⟩
  · rintro ⟨d,rd,g'⟩
    exact ⟨_,(j.real_iff _).mpr rd,(diag d rd).mpr g'⟩

theorem all_basic_step (mf : Word.allBasic h f) :
    ∃ p, code M p ∧ represented M p f ∧ functionStep M p f := by
  obtain ⟨p,r⟩ := (codedMap_iff _).mp ((Word.allBasic_iff h _).mp mf)
  exact ⟨p,r.2.1,r,function_step h r⟩
end Brief824.Degree
