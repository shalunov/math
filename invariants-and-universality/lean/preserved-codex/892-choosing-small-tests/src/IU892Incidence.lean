import IU892CountFold
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

def Tag (rev : Bool) (t x y : X) := if rev then OP t y x else OP t x y

theorem tagD {α : Type*} (rev : Bool) (t x y : α) :
    D fun e : α → X => Tag rev (e t) (e x) (e y) := by
  cases rev <;> exact D.OP _ _ _

theorem Tag.ident {rev : Bool} (v : Tag rev t i j) (u : Tag rev t x y) :
    i = x ∧ j = y := by
  cases rev
  · exact OP.inj v u
  exact And.symm (OP.inj v u)

theorem tagged_card (Z : ZF X) {rev : Bool}
    (e : ∀ p, p ∈ₘ a ↔ p ∈ₘ V ∧ ∃ y, Tag rev p i y)
    (q : ∀ y, y ∈ₘ b ↔ ∃ p, p ∈ₘ V ∧ Tag rev p i y) (h : CardAs n b) :
    CardAs n a := by
  obtain ⟨f,g,k,s⟩ := h
  obtain ⟨r,u,m⟩ := Z.makeMap n a (fun v => ∃ y, Get (v (par f)) (v fstV) y ∧
    Tag rev (v sndV) (v (par i)) y) (by apply D.ex; apply D.conj; apply D.Get; apply tagD)
    (by intro x xn
        obtain ⟨y,l⟩ := g.total xn
        obtain ⟨p,pv,t⟩ := (q _).mp (g.range l)
        refine ⟨p,⟨(e _).mpr ⟨pv,y,t⟩,y,l,t⟩,?_⟩
        rintro v ⟨_,z,h,o⟩
        obtain rfl := g.single h l
        cases rev <;> exact Z.uniqOp o t)
  change ∀ x v, Get r x v → ∃ y, Get f x y ∧ Tag rev v i y at m
  refine ⟨r,u,?_,?_⟩
  · intro x z p hx hz
    obtain ⟨y,l,t⟩ := m _ _ hx
    obtain ⟨y',l',t'⟩ := m _ _ hz
    obtain rfl := (t.ident t').2
    exact k _ _ _ l l'
  intro p pa
  obtain ⟨pv,y,t⟩ := (e p).mp pa
  obtain ⟨j,l⟩ := s _ ((q _).mpr ⟨p,pv,t⟩)
  obtain ⟨v,d⟩ := u.total (g.1.domain l)
  obtain ⟨z,l',t'⟩ := m _ _ d
  obtain rfl := g.single l' l
  have eq : v = p := by cases rev <;> exact Z.uniqOp t' t
  exact ⟨j,eq ▸ d⟩

theorem incidence_bound (rev : Bool) (i j : N B) {n : N B} (card : CardAs n.v T)
    (hV : ∀ p, p ∈ₘ V → ∃ x y, x ∈ₘ T ∧ Tag rev p x y)
    (row : ∀ x, x ∈ₘ T → ∃ b, (∀ y, y ∈ₘ b ↔ ∃ p, p ∈ₘ V ∧ Tag rev p x y) ∧
      ∃ q : N B, CardAs q.v b ∧ Cmp rev i (times q j)) :
    ∃ p : N B, CardAs p.v V ∧ Cmp rev (times n i) (times p j) := by
  obtain ⟨L,hL,r⟩ := Grouped.build Z T (fun e => ∀ p, p ∈ₘ e sndV ↔
    p ∈ₘ e (par V) ∧ ∃ y, Tag rev p (e fstV) y)
    (by apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom; apply D.ex; apply tagD)
    (by intro x _
        obtain ⟨a,h⟩ := Z.cut V (fun e => ∃ y, Tag rev (e arg) (e (param x)) y)
          (by apply D.ex; apply tagD)
        exact ⟨a,h,fun _ k => Z.ext fun p => (k p).trans (h p).symm⟩)
  change ∀ x a, Get L x a → ∀ p, p ∈ₘ a ↔ p ∈ₘ V ∧ ∃ y, Tag rev p x y at r
  refine count_fold Z hw rev i j hL ?_ ?_ card (BM.sub_refl T) ?_
  · intro x z a b l u ne p pa pb
    obtain ⟨_,y,s⟩ := (r _ _ l p).mp pa
    obtain ⟨_,y',s'⟩ := (r _ _ u p).mp pb
    exact ne (s.ident s').1
  · intro x a e
    obtain ⟨b,u,q,t,o⟩ := row x (hL.domain e)
    exact ⟨q,tagged_card Z (r _ _ e) u t,o⟩
  intro p
  constructor
  · intro pv
    obtain ⟨x,y,xt,e⟩ := hV _ pv
    obtain ⟨a,l⟩ := hL.2.1 _ xt
    exact ⟨x,a,xt,l,(r _ _ l p).mpr ⟨pv,y,e⟩⟩
  rintro ⟨x,a,_,l,pa⟩
  exact ((r _ _ l p).mp pa).1

#print axioms incidence_bound
end IU892Transfer
