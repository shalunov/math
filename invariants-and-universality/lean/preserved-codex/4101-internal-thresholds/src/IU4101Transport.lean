import IU4103Compare
import IU4103Interval
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def inj (f : V) := ∀ x y z, val f x z → val f y z → x = y

def onto (f : V) (B : V → Prop) := ∀ y, B y → ∃ x, val f x y

def kernel (f x y : V) := ∃ z, val f x z ∧ val f y z

theorem rowSet {F i : V} {A : V → Prop} (g : fam F A) (hi : A i) :
    internal (row F i) := by
  obtain ⟨r,hr⟩ := total g hi
  exact ⟨r, fun x => ⟨fun h => ⟨r,hr,h⟩,fun ⟨_,v,h⟩ => (unique g v hr) ▸ h⟩⟩

theorem idGraph (H : ZF V) {A B : V → Prop} (ha : internal A)
    (h : ∀ x, A x → B x) : ∃ f, graph f A B ∧ ∀ x y, val f x y ↔ A x ∧ y = x := by
  obtain ⟨a,ha⟩ := ha
  exact makeGraph H ⟨a,ha⟩ (fun x y => y = x) (ex (both (pairF 1 2 0) (.eq 0 2)))
    (fun _ => a) (by intros; simp only [exS,andS,pairS,sat,push])
    (by intro x y hx e; exact e.symm ▸ h x hx) (fun x _ => ⟨x,fun _ => Iff.rfl⟩)

theorem incl (H : ZF V) {A B : V → Prop} (ha : internal A)
    (h : ∀ x, A x → B x) : emb A B := by
  obtain ⟨f,g,e⟩ := idGraph H ha h
  exact ⟨f,g,fun x y z l r => ((e x z).mp l).2.symm.trans ((e y z).mp r).2⟩

theorem kerEq {A B : V → Prop} {f x y u v : V} (g : graph f A B)
    (s : val f x u) (t : val f y v) : kernel f x y ↔ u = v :=
  ⟨fun ⟨_,l,r⟩ => (unique g s l).trans (unique g r t),
    fun h => ⟨v,h ▸ s,t⟩⟩

/-- Descend a graph without choosing points of the fibers. The first
graph is a presentation of B, and the second is constant over its kernel. -/
theorem descend (H : ZF V) {A B C : V → Prop} {p f : V} (hb : internal B)
    (gp : graph p A B) (sur : onto p B) (gf : graph f A C)
    (respect : ∀ x y, kernel p x y → kernel f x y) :
    ∃ d, graph d B C ∧ ∀ x z, val d x z ↔ ∃ r, val p r x ∧ val f r z := by
  obtain ⟨d,gd,e⟩ := makeGraph (B := C) H hb (fun x z => ∃ r, val p r x ∧ val f r z)
    (ex (both (pairF 1 2 0) (ex (both (valF 4 0 3) (valF 5 0 1)))))
    (push p fun _ => f) (by intros; simp only [exS,andS,pairS,valS,push])
    (fun _ _ _ ⟨_,_,k⟩ => (typed gf k).2) (by
      intro x hx
      obtain ⟨r,u⟩ := sur x hx
      obtain ⟨z,v⟩ := total gf (typed gp u).1
      exact ⟨z,fun y => ⟨fun ⟨s,a,b⟩ => (kerEq gf b v).mp (respect s r ⟨x,a,u⟩),
        fun k => ⟨r,u,k.symm ▸ v⟩⟩⟩)
  exact ⟨d,gd,fun x y => (e x y).trans
    (and_iff_right_of_imp fun ⟨_,k,_⟩ => (typed gp k).2)⟩

theorem chain (H : ZF V) {A B C : V → Prop} {p f : V}
    (gp : graph p A B) (gf : graph f B C) :
    ∃ d, graph d A C ∧ ∀ x z, val d x z ↔ ∃ r, val p x r ∧ val f r z := by
  obtain ⟨d,gd,e⟩ := makeGraph (B := C) H (graphDomain H gp)
    (fun x z => ∃ r, val p x r ∧ val f r z)
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0) (valF 5 0 1)))))
    (push p fun _ => f) (by intros; simp only [exS,andS,pairS,valS,push])
    (fun _ _ _ ⟨_,_,k⟩ => (typed gf k).2) (by
      intro x hx
      obtain ⟨r,u⟩ := total gp hx
      obtain ⟨z,v⟩ := total gf (typed gp u).2
      refine ⟨z,fun y => ⟨fun ⟨s,a,b⟩ => ?_,fun k => ⟨r,u,k.symm ▸ v⟩⟩⟩
      exact unique gf ((unique gp a u) ▸ b) v)
  exact ⟨d,gd,fun x y => (e x y).trans
    (and_iff_right_of_imp fun ⟨_,k,_⟩ => (typed gp k).1)⟩

def Fiber (A f z B : V) := ∀ x, x ∈ B ↔ x ∈ A ∧ val f x z

theorem fiberSet (H : ZF V) (A f z : V) : ∃ B, Fiber A f z B :=
  sep H A (fun x => val f x z) (valF 1 0 2) (push f fun _ => z)
    (by intro; simp only [valS,push])

theorem restrictGraph (H : ZF V) {A B C D : V → Prop} {f : V} (g : graph f A B)
    (hc : internal C) (s : ∀ x, C x → A x) (t : ∀ x z, C x → val f x z → D z) :
    ∃ d, graph d C D ∧ ∀ x z, val d x z ↔ C x ∧ val f x z := by
  exact makeGraph H hc (val f) (ex (both (pairF 1 2 0) (valF 3 2 0)))
    (fun _ => f) (by intros; simp only [exS,andS,pairS,valS,push])
    t (fun x h => g.2 x (s x h))

theorem classGraph (H : ZF V) {D P j : V}
    (refl : ∀ x, x ∈ D → meet P j x x)
    (sym : ∀ x y, x ∈ D → y ∈ D → meet P j x y → meet P j y x)
    (trans : ∀ x y z, x ∈ D → y ∈ D → z ∈ D → meet P j x y → meet P j y z → meet P j x z) :
    ∃ q, graph q (el D) (cls (el D) (meet P j)) ∧ onto q (cls (el D) (meet P j)) ∧
      (∀ x y, x ∈ D → y ∈ D → (kernel q x y ↔ meet P j x y)) ∧
      ∀ x A, val q x A → ∀ y, y ∈ A ↔ y ∈ D ∧ meet P j x y := by
  let F := fun x A : V => ∀ y, y ∈ A ↔ y ∈ D ∧ meet P j x y
  obtain ⟨q,g,e⟩ := makeGraph (A := el D) (B := cls (el D) (meet P j))
    H ⟨D,fun _ => Iff.rfl⟩ F
    (ex (both (pairF 1 2 0) (.all (iffF (.mem 0 1) (both (.mem 0 4) (meetF 5 6 3 0))))))
    (push D (push P fun _ => j))
    (by intros; simp only [F,exS,andS,pairS,iffS,meetS,sat,push])
    (fun x _ hx h => ⟨x,hx,h⟩) (by
      intro x _
      obtain ⟨A,k⟩ := sep H D (meet P j x) (meetF 1 2 3 0)
        (push P (push j fun _ => x)) (by intro; simp only [meetS,push])
      exact ⟨A,fun B => ⟨fun h => ext H fun y => (h y).trans (k y).symm,
        fun h => h.symm ▸ (show F x A from k)⟩⟩)
  refine ⟨q,g,?_,?_,fun x A h => ((e x A).mp h).2⟩
  · rintro A ⟨x,hx,k⟩
    exact ⟨x,(e x A).mpr ⟨hx,k⟩⟩
  · intro x y hx hy
    constructor
    · rintro ⟨A,l,r⟩
      exact ((((e x A).mp l).2 y).mp ((((e y A).mp r).2 y).mpr ⟨hy,refl y hy⟩)).2
    · intro m
      obtain ⟨A,l⟩ := total g hx
      refine ⟨A,l,(e y A).mpr ⟨hy,fun z => (((e x A).mp l).2 z).trans ?_⟩⟩
      exact and_congr_right fun hz => ⟨trans y x z hy hx hz (sym x y hx hy m),trans x y z hx hy hz m⟩
end IU4101
