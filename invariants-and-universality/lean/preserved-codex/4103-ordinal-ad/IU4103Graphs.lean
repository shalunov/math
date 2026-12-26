import IU4103Internal
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

def internal (A : V → Prop) := ∃ a : V, ∀ x : V, x ∈ a ↔ A x

theorem sep (H : ZF V) (a : V) (A : V → Prop)
    (p : F) (s : Nat → V) (eqn : ∀ x : V, sat p (push x s) ↔ A x) :
    internal (fun x => x ∈ a ∧ A x) := by
  obtain ⟨b,h⟩ := H.2.2.2.2.2.2.1 p s a
  exact ⟨b,fun x => (h x).trans (and_congr_right fun _ => eqn x)⟩

theorem graphDomain (H : ZF V) {A B : V → Prop} {f : V} (g : graph f A B) :
    internal A := by
  obtain ⟨u,hu⟩ := H.2.2.2.2.1 f
  obtain ⟨v,hv⟩ := H.2.2.2.2.1 u
  obtain ⟨a,ha⟩ := sep H v (fun x => ∃ y, val f x y)
    (ex (valF 2 1 0)) (fun _ => f) (by intros; simp only [exS,valS,push])
  refine ⟨a, fun x => (ha x).trans ⟨fun ⟨_,_,k⟩ => (typed g k).1,fun hx => ?_⟩⟩
  obtain ⟨y,hy⟩ := total g hx
  refine ⟨?_,y,hy⟩
  obtain ⟨p,hp,b,c,hb,_,ht⟩ := hy
  exact (hv x).mpr ⟨b,(hu b).mpr ⟨p,hp,(ht b).mpr (.inl rfl)⟩,(hb x).mpr (.inl rfl)⟩

/-- Functional replacement takes the Kuratowski pair as its result.
No external map is used to populate a graph. -/
theorem makeGraph (H : ZF V) {A B : V → Prop} (dom : internal A)
    (D : V → V → Prop)
    (p : F) (s : Nat → V)
    (eqn : ∀ x z : V, sat p (push z (push x s)) ↔ ∃ y, pair z x y ∧ D x y)
    (out : ∀ x y, A x → D x y → B y)
    (fn : ∀ x, A x → ∃ y, ∀ z, D x z ↔ z = y) :
    ∃ f, graph f A B ∧ ∀ x y, val f x y ↔ A x ∧ D x y := by
  obtain ⟨a,ha⟩ := dom
  obtain ⟨f,hf⟩ := H.2.2.2.2.2.2.2 p s a (by
    intro x hx
    obtain ⟨y,hy⟩ := fn x ((ha x).mp hx)
    obtain ⟨r,hr⟩ := pairExists H x y
    refine ⟨r,fun z => (eqn x z).trans ⟨fun ⟨t,ht,kt⟩ => ?_, ?_⟩⟩
    · have e := (hy t).mp kt
      subst t
      exact pairEq H ht hr
    · rintro rfl
      exact ⟨y,hr,(hy y).mpr rfl⟩)
  have hv : ∀ x y, val f x y ↔ A x ∧ D x y := by
    intro x y
    constructor
    · rintro ⟨q,hq,g⟩
      obtain ⟨i,hi,k⟩ := (hf q).mp hq
      obtain ⟨j,e,t⟩ := (eqn i q).mp k
      obtain ⟨rfl,rfl⟩ := pairInj g e
      exact ⟨(ha x).mp hi,t⟩
    · rintro ⟨hx,d⟩
      obtain ⟨q,hq⟩ := pairExists H x y
      exact ⟨q,(hf q).mpr ⟨x,(ha x).mpr hx,(eqn x q).mpr ⟨y,hq,d⟩⟩,hq⟩
  refine ⟨f,⟨?_,?_⟩,hv⟩
  · intro q hq
    obtain ⟨i,hi,k⟩ := (hf q).mp hq
    obtain ⟨j,e,t⟩ := (eqn i q).mp k
    have ai := (ha i).mp hi
    exact ⟨i,j,ai,out i j ai t,e⟩
  · intro x hx
    obtain ⟨y,hy⟩ := fn x hx
    exact ⟨y,fun z => (hv x z).trans ((and_iff_right hx).trans (hy z))⟩

theorem compose (H : ZF V) {A B C : V → Prop} (ab : emb A B) (bc : emb B C) :
    emb A C := by
  obtain ⟨f,hf,if'⟩ := ab
  obtain ⟨g,hg,ig⟩ := bc
  obtain ⟨m,hm,em⟩ := makeGraph (B := C) H (graphDomain H hf)
    (fun x y => ∃ z, val f x z ∧ val g z y)
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0) (valF 5 0 1)))))
    (push f fun _ => g) (by intros; simp only [exS,andS,pairS,valS,push])
    (fun _ _ _ ⟨_,_,h⟩ => (typed hg h).2) (by
      intro x hx
      obtain ⟨z,k⟩ := total hf hx
      obtain ⟨y,l⟩ := total hg (typed hf k).2
      refine ⟨y,fun t => ⟨fun ⟨b,u,v⟩ => ?_,fun e => ⟨z,k,e.symm ▸ l⟩⟩⟩
      have eq := unique hf u k
      subst b
      exact unique hg v l)
  refine ⟨m,hm,?_⟩
  intro x y z xz yz
  obtain ⟨_,d,p,q⟩ := (em x z).mp xz
  obtain ⟨_,e,r,t⟩ := (em y z).mp yz
  have eq := ig d e z q t
  subst e
  exact if' x y d p r
end IU4103
