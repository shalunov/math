import IU4101FixedCodes
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def Quot (X R j : V) := cls (el X) (meet R j)

theorem allRep (H : ZF V) {w a L C E Q X B R j : V}
    (ha : ord a) (D : Raw w a L C E Q X B R) (ja : le j a) :
    ∃ q, Represents X R j Q q := by
  by_cases v : void j
  · obtain ⟨q,g,m⟩ := constantGraph (A := el X) H ⟨X,fun _ => Iff.rfl⟩
      ((zeroRow H D.tw ja v j).mpr rfl)
    exact ⟨q,g,fun x y hx hy => ⟨fun _ i ij => (v i ij).elim,fun _ =>
      ⟨j,(m x j).mpr ⟨hx,rfl⟩,(m y j).mpr ⟨hy,rfl⟩⟩⟩⟩
  exact rawRep H ha D ja v

theorem rawClasses (H : ZF V) {X R j f : V} {Y : V → Prop}
    (gf : graph f (el X) Y)
    (test : ∀ x y, x ∈ X → y ∈ X → (kernel f x y ↔ meet R j x y)) :
    ∃ q, graph q (el X) (Quot X R j) ∧ onto q (Quot X R j) ∧
      (∀ x y, x ∈ X → y ∈ X → (kernel q x y ↔ meet R j x y)) ∧
      ∀ x A, val q x A → rawClass X R j x A := by
  apply classGraph H
  · intro x hx
    obtain ⟨z,v⟩ := total gf hx
    exact (test x x hx hx).mp ⟨z,v,v⟩
  · intro x y hx hy m
    obtain ⟨z,u,v⟩ := (test x y hx hy).mpr m
    exact (test y x hy hx).mp ⟨z,v,u⟩
  · intro x y z hx hy hz m n
    obtain ⟨s,u,v⟩ := (test x y hx hy).mpr m
    obtain ⟨t,l,r⟩ := (test y z hy hz).mpr n
    exact (test x z hx hz).mp ⟨s,u,(unique gf l v) ▸ r⟩

theorem internalRange (H : ZF V) {A B : V → Prop} {q : V}
    (g : graph q A B) (s : onto q B) : internal B := by
  obtain ⟨T,k⟩ := rangeSetExists H q
  exact ⟨T,fun y => ((k T).mpr rfl y).trans ⟨fun ⟨_,l⟩ => (typed g l).2,s y⟩⟩

theorem descentInj (H : ZF V) {X R j f : V} {Y : V → Prop}
    (gf : graph f (el X) Y)
    (test : ∀ x y, x ∈ X → y ∈ X → (kernel f x y ↔ meet R j x y)) :
    emb (Quot X R j) Y := by
  obtain ⟨q,g,s,k,_⟩ := rawClasses H gf test
  have same (x y : V) (hx : x ∈ X) (hy : y ∈ X) := (k x y hx hy).trans (test x y hx hy).symm
  obtain ⟨d,m,t⟩ := descend H (internalRange H g s) g s gf (by
    rintro x y ⟨z,l,r⟩
    exact (same x y (typed g l).1 (typed g r).1).mp ⟨z,l,r⟩)
  refine ⟨d,m,?_⟩
  intro A B z az bz
  obtain ⟨x,l,u⟩ := (t _ _).mp az
  obtain ⟨y,r,v⟩ := (t _ _).mp bz
  exact (kerEq g l r).mp ((same x y (typed g l).1 (typed g r).1).mpr ⟨z,u,v⟩)

/-- The upper map is on raw representatives and need not cover the
entire target. Its descent suffices to feed an arbitrary set map into
a common canonizer on the top diagram classes. -/
theorem canonizedGraph (H : ZF V) {w a X B R Q q f Z : V}
    (hw : omega w) (sim : Simultaneous w X B R a)
    (rep : Represents X R a Q q) (gf : graph f (row Q a) (el Z)) :
    ∃ j p h, le j a ∧ Represents X R a Q p ∧ graph h (el X) (el Z) ∧
      (∀ x z, val h x z ↔ ∃ u, val p x u ∧ val f u z) ∧
      ∀ x y, x ∈ X → y ∈ X → (kernel h x y ↔ meet R j x y) := by
  obtain ⟨d,gd,sd,kd,ed⟩ := rawClasses H rep.1 rep.2
  obtain ⟨c,gc,ec⟩ := descend H (internalRange H gd sd) gd sd rep.1 (by
    rintro x y ⟨z,l,r⟩
    have hx := (typed gd l).1
    have hy := (typed gd r).1
    exact (rep.2 x y hx hy).mpr ((kd x y hx hy).mp ⟨z,l,r⟩))
  obtain ⟨g,gg,eg⟩ := chain H gc gf
  obtain ⟨r,j,gr,ja,sr,ck⟩ := singletonCommon H hw sim (retype gg (fun _ _ _ => trivial))
  obtain ⟨p,gp,ep⟩ := chain H gr rep.1
  obtain ⟨h,gh,eh⟩ := chain H gp gf
  refine ⟨j,p,h,ja,⟨gp,?_⟩,gh,eh,?_⟩
  · intro x y hx hy
    obtain ⟨u,xu⟩ := total gr hx
    obtain ⟨v,yv⟩ := total gr hy
    have hu := (typed gr xu).2
    have hv := (typed gr yv).2
    obtain ⟨s,us⟩ := total rep.1 hu
    obtain ⟨t,vt⟩ := total rep.1 hv
    exact (kerEq gp ((ep _ _).mpr ⟨u,xu,us⟩) ((ep _ _).mpr ⟨v,yv,vt⟩)).trans
      ((kerEq rep.1 us vt).symm.trans ((rep.2 _ _ hu hv).trans (sr _ _ _ _ xu yv).symm))
  · intro x y hx hy
    obtain ⟨u,xu⟩ := total gr hx
    obtain ⟨v,yv⟩ := total gr hy
    obtain ⟨A,uA⟩ := total gd (typed gr xu).2
    obtain ⟨D,vD⟩ := total gd (typed gr yv).2
    have link (x u A : V) (xu : val r x u) (uA : val d u A) : ∃ z, val h x z ∧ val g A z := by
      obtain ⟨s,us⟩ := total rep.1 (typed gr xu).2
      obtain ⟨z,sz⟩ := total gf (typed rep.1 us).2
      exact ⟨z,(eh _ _).mpr ⟨s,(ep _ _).mpr ⟨u,xu,us⟩,sz⟩,
        (eg _ _).mpr ⟨s,(ec _ _).mpr ⟨u,uA,us⟩,sz⟩⟩
    obtain ⟨_,l,m⟩ := link _ _ _ xu uA
    obtain ⟨_,p',q'⟩ := link _ _ _ yv vD
    exact (kerEq gh l p').trans ((kerEq gg m q').symm.trans
      (ck _ _ _ _ _ _ xu yv (ed _ _ uA) (ed _ _ vD)))
end IU4101.Charts
