import Cones824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Degree
open Relative Run
universe u
variable {M : Sets.{u}} (h : ZF M) {p f : M.obj}

include h
/-- On the original relative hierarchy, an outer eventual section meets
every inner cone even after taking the intersection over a whole degree. -/
theorem relative_hits (cp : code M p)
    (g : ∀ x, real M x → ideal M p x)
    (v : ∀ r, real M r → cone M (fun x => I M p x r)) :
    ∃ (D : Sets.{u}) (e : Inner D M) (a q : D.obj),
      pureZFC D ∧ code D a ∧ e.i a = p ∧
      (∀ x, (∃ y, e.i y = x) ↔ inside M p x) ∧ (∀ y, inside D a y) ∧
      sharesOrdinals e ∧ e.i D.omega = M.omega ∧ insideStep e a q ∧
      (∀ x, real D x → ideal D a x) ∧
      (∀ r, real D r → ¬ cone D (fun x => ¬ I D q x r)) ∧
      (∀ r, real D r → ∀ b, real D b → ∃ x, real D x ∧ tle D b x ∧
        I D q x r ∧ across D a x r ∧ I D a x r) ∧
      (cone D (fun x => I D a x x) → cone M (fun x => I M p x x)) := by
  obtain ⟨D,e,a,q,z,ca,u,r,t,o,w,s,d,f'⟩ := relative_payoff h cp
  have vv : ∀ r, real M r → cone M (fun x => I M (e.i a) x r) := by
    rw [u]
    exact v
  exact ⟨D,e,a,q,z,ca,u,r,t,o,w,s,(d g).1,
    fun y ry => inner_code_no_failures e s.1 s.2.1 ry (vv _ ((e.real_iff _).mpr ry)),
    inner_hits e s.1 s.2.1 vv,f'⟩

/-- The parameter of the hierarchy is the original map code. The
principal test and the invariant intersection are computed inside it. -/
theorem function_hits (mf : represented M p f)
    (v : ∀ r, real M r → cone M (fun x => tle M r (M.app f x))) :
    ∃ (D : Sets.{u}) (e : Inner D M) (a g q t : D.obj),
      pureZFC D ∧ code D a ∧ e.i a = p ∧
      (∀ x, (∃ y, e.i y = x) ↔ inside M p x) ∧ (∀ y, inside D a y) ∧
      sharesOrdinals e ∧ e.i D.omega = M.omega ∧
      represented D a g ∧ Word.allBasic e.inside g ∧
      (∀ x, real D x → M.app f (e.i x) = e.i (D.app g x)) ∧
      code D q ∧ principal D a q ∧ insideStep e q t ∧
      (∀ r, real D r → ¬ cone D (fun x => ¬ I D t x r)) ∧
      (∀ r, real D r → ∀ b, real D b → ∃ x, real D x ∧ tle D b x ∧ I D t x r ∧
        (∀ y, real D y → equivalent D x y → tle D r (D.app g y)) ∧ tle D r (D.app g x)) ∧
      (cone D (fun x => tle D x (D.app g x)) → cone M (fun x => tle M x (M.app f x))) := by
  obtain ⟨D,e,a,g,q,t,z,ca,u,r,d,o,w,m,b,l,c,k,s,J,K,_,_,f'⟩ := function_step h mf
  have vv : ∀ y, real M y → cone M (fun x => I M (e.i q) x y) := by
    intro y ry
    obtain ⟨B,rb,A⟩ := v y ry
    exact ⟨B,rb,fun x rx v' => (J x y rx ry).mpr (A _ rx v')⟩
  refine ⟨D,e,a,g,q,t,z,ca,u,r,d,o,w,m,b,l,c,k,s,
    fun y ry => inner_code_no_failures e s.1 s.2.1 ry (vv _ ((e.real_iff _).mpr ry)),?_,f'⟩
  intro y ry B rb
  obtain ⟨x,rx,i,j,v',m'⟩ := inner_hits e s.1 s.2.1 vv y ry B rb
  exact ⟨x,rx,i,j,fun l' rl eq => (K _ _ rl ry).mp (v' l' rl eq),(K _ _ rx ry).mp m'⟩

theorem all_basic_hits (mf : Word.allBasic h f)
    (v : ∀ r, real M r → cone M (fun x => tle M r (M.app f x))) :
    ∃ (p : M.obj) (D : Sets.{u}) (e : Inner D M) (a g q t : D.obj),
      represented M p f ∧ pureZFC D ∧ code D a ∧ e.i a = p ∧
      (∀ x, (∃ y, e.i y = x) ↔ inside M p x) ∧
      sharesOrdinals e ∧ e.i D.omega = M.omega ∧
      represented D a g ∧ Word.allBasic e.inside g ∧
      (∀ x, real D x → M.app f (e.i x) = e.i (D.app g x)) ∧
      code D q ∧ principal D a q ∧ insideStep e q t ∧
      (∀ r, real D r → ¬ cone D (fun x => ¬ I D t x r)) ∧
      (∀ r, real D r → ∀ b, real D b → ∃ x, real D x ∧ tle D b x ∧ I D t x r ∧
        (∀ y, real D y → equivalent D x y → tle D r (D.app g y)) ∧ tle D r (D.app g x)) ∧
      (cone D (fun x => tle D x (D.app g x)) → cone M (fun x => tle M x (M.app f x))) := by
  obtain ⟨p,_,m,_⟩ := all_basic_step h mf
  obtain ⟨D,e,a,g,q,t,z,ca,u,r,_,b⟩ := function_hits h m v
  exact ⟨p,D,e,a,g,q,t,m,z,ca,u,r,b⟩
end Brief824.Degree
