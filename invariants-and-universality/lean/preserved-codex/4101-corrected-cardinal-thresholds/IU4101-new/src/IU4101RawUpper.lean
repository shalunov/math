import IU4101RawLower
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

/-- One projection out of the entire raw quotient. Its target is the
actual row at t. No simultaneous choices of class members are used. -/
theorem rawProjection (H : ZF V) {X R Q a t p : V} (ha : ord a)
    (ta : le t a) (rep : Represents X R a Q p) {q : V} (tRep : Represents X R t Q q) :
    ∃ f, graph f (Quot X R a) (row Q t) ∧
      ∀ A u, val f A u → ∃ x, x ∈ X ∧ rawClass X R a x A ∧ val q x u := by
  obtain ⟨d,g,s,k,m⟩ := rawClasses H rep.1 rep.2
  obtain ⟨f,gf,e⟩ := descend H (internalRange H g s) g s tRep.1 (by
    rintro x y ⟨z,l,r⟩
    have hx := (typed g l).1
    have hy := (typed g r).1
    have same := (k _ _ hx hy).mp ⟨z,l,r⟩
    exact (tRep.2 _ _ hx hy).mpr fun i hi => same i (subOfLe ha ta _ hi))
  refine ⟨f,gf,?_⟩
  intro A u v
  obtain ⟨x,l,r⟩ := (e A u).mp v
  exact ⟨x,(typed g l).1,m _ _ l,r⟩

/-- A nonempty fiber of the composite sits inside the extensions of
a single prefix. Its witness is chosen after fixing the fiber. -/
theorem fiberLocation (H : ZF V) {a X R Q t q f Z T z s : V}
    (ha : ord a) (ta : le t a) (g : Represents X R t Q q)
    (gs : graph s (row Q a) (Quot X R a)) (si : inj s)
    (addr : ∀ x u, val f x u → ∃ A y v, val s x A ∧ y ∈ X ∧
      rawClass X R a y A ∧ val q y v ∧ val Z v u)
    (zi : inj Z) (fiber : ∀ x, x ∈ T ↔ row Q a x ∧ val f x z) (nt : ¬ void T) :
    ∃ D, Quot X R t D ∧ emb (el T) (Quot D R a) := by
  obtain ⟨x,xt,_⟩ := H.2.1 T nt
  obtain ⟨_,y,v,_,hy,_,yv,vz⟩ := addr _ _ ((fiber x).mp xt).2
  obtain ⟨d,gd,_,_,ed⟩ := rawClasses H g.1 g.2
  obtain ⟨D,yd⟩ := total gd hy
  have loc (r : V) : r ∈ D ↔ r ∈ X ∧ val q r v := by
    refine (ed y D yd r).trans (and_congr_right fun hr => ?_)
    obtain ⟨u,ru⟩ := total g.1 hr
    exact (g.2 _ _ hy hr).symm.trans ((kerEq g.1 yv ru).trans
      ⟨fun e => e.symm ▸ ru,fun rv => unique g.1 rv ru⟩)
  obtain ⟨l,gl,el'⟩ := restrictGraph (C := el T) (D := Quot D R a) H gs ⟨T,fun _ => Iff.rfl⟩
    (fun r rt => ((fiber r).mp rt).1) (by
      intro r A rt rA
      obtain ⟨A',b,u,rA',hb,cl,bu,uz⟩ := addr _ _ ((fiber _).mp rt).2
      have eq := unique gs rA' rA
      have eu := zi _ _ _ uz vz
      subst A' u
      refine ⟨b,(loc b).mpr ⟨hb,bu⟩,fun c => (cl c).trans ⟨?_,?_⟩⟩
      · rintro ⟨hc,bc⟩
        obtain ⟨k,ck⟩ := total g.1 hc
        have vk := (kerEq g.1 bu ck).mp ((g.2 _ _ hb hc).mpr
          (fun j jt => bc j (subOfLe ha ta _ jt)))
        exact ⟨(loc c).mpr ⟨hc,vk.symm ▸ ck⟩,bc⟩
      · exact fun p => ⟨((loc c).mp p.1).1,p.2⟩)
  exact ⟨D,(typed gd yd).2,l,gl,fun x y z l' r' => si x y z
    ((el' _ _).mp l').2 ((el' _ _).mp r').2⟩

theorem upperApplication (H : ZF V) {w a L C E Q X B R t d Z : V}
    (ha : ord a) (D : Raw w a L C E Q X B R)
    (top : emb (row Q a) (Quot X R a)) (cap : TailUpper X R Q a)
    (ta : le t a) (td : tail t a d) (inc : emb (row Q t) (el Z)) :
    ∃ f, graph f (row Q a) (el Z) ∧
      (∀ z, ∃ T : V, ∀ x, x ∈ T ↔ row Q a x ∧ val f x z) ∧
      ∀ z T, (∀ x, x ∈ T ↔ row Q a x ∧ val f x z) → emb (el T) (row Q d) := by
  obtain ⟨_,rep⟩ := allRep H ha D (.inr rfl)
  obtain ⟨q,g⟩ := allRep H ha D ta
  obtain ⟨r,gr,take'⟩ := rawProjection H ha ta rep g
  obtain ⟨s,gs,si⟩ := top
  obtain ⟨m,gm,mi⟩ := inc
  obtain ⟨u,gu,eu⟩ := chain H gs gr
  obtain ⟨f,gf,ef⟩ := chain H gu gm
  refine ⟨f,gf,?_,?_⟩
  · intro z
    obtain ⟨A,c⟩ := graphDomain H gf
    obtain ⟨T,h⟩ := fiberSet H A f z
    exact ⟨T,fun x => (h x).trans (and_congr_left fun _ => c x)⟩
  intro z T fiber
  by_cases t0 : void T
  · exact incl H ⟨T,fun _ => Iff.rfl⟩ (fun x hx => (t0 x hx).elim)
  have addr (x z' : V) (v : val f x z') : ∃ A y k, val s x A ∧ y ∈ X ∧
      rawClass X R a y A ∧ val q y k ∧ val m k z' := by
    obtain ⟨k,xk,kz⟩ := (ef x z').mp v
    obtain ⟨A,xA,Ak⟩ := (eu x k).mp xk
    obtain ⟨y,hy,c,yk⟩ := take' A k Ak
    exact ⟨A,y,k,xA,hy,c,yk,kz⟩
  obtain ⟨A,cl,l⟩ := fiberLocation H ha ta g gs si addr mi fiber t0
  exact compose H l (cap t d ta td A cl)
end IU4101.Charts
