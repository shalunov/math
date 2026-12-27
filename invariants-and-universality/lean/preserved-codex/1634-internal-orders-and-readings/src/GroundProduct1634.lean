import CohenRealization1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative
variable (P Q : InternalForcing M)

def bothLe (x y : ZFSet.{u}) :=
  ∃ p ∈ P.carrier, ∃ q ∈ Q.carrier, x = pair p q ∧
    ∃ a ∈ P.carrier, ∃ b ∈ Q.carrier, y = pair a b ∧
      pair p a ∈ P.orderCode ∧ pair q b ∈ Q.orderCode

theorem bothRead (p a : P.Conditions) (q b : Q.Conditions) :
    bothLe P Q (pair p.val q.val) (pair a.val b.val) ↔ P.le p a ∧ Q.le q b := by
  constructor
  · rintro ⟨p',_,q',_,e,a',_,b',_,f,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp f
    exact h
  exact fun h => ⟨_,p.property,_,q.property,rfl,_,a.property,_,b.property,rfl,h⟩

theorem product_exists (U : Space M) : ∃ R, IsProduct P Q R := by
  let C := prod P.carrier Q.carrier
  have hc := U.prod P.carrier_mem Q.carrier_mem
  have hv := ((two P.order_mem Q.order_mem).cons Q.carrier_mem).cons P.carrier_mem
  have v := (hv.cons hc).cons hc
  have m : relation C C (bothLe P Q) ∈ M := by
    apply relation_mem U hc hc hv
    exact Test.someIn U (parameter v 2).up.up
      (Test.someIn U (parameter v 3).up.up.up
        ((Test.pairIs U Slot.new.up Slot.new Slot.new.up.up.up).and
          (Test.someIn U (parameter v 2).up.up.up.up
            (Test.someIn U (parameter v 3).up.up.up.up.up
              ((Test.pairIs U Slot.new.up Slot.new Slot.new.up.up.up.up).and
                ((Test.edge U Slot.new.up.up.up Slot.new.up (parameter v 4).up.up.up.up.up.up).and
                  (Test.edge U Slot.new.up.up Slot.new (parameter v 5).up.up.up.up.up.up)))))))
  have decomp (x) (hx : x ∈ C) :
      ∃ p : P.Conditions, ∃ q : Q.Conditions, x = pair p.val q.val := by
    obtain ⟨p,hp,q,hq,e⟩ := mem_prod.mp hx
    exact ⟨⟨_,hp⟩,⟨_,hq⟩,e⟩
  have re : ∀ p ∈ C, bothLe P Q p p := by
    intro x hx
    obtain ⟨p,q,rfl⟩ := decomp _ hx
    exact (bothRead P Q p p q q).mpr ⟨P.refl _,Q.refl _⟩
  have tr : ∀ p ∈ C, ∀ q ∈ C, ∀ r ∈ C, bothLe P Q p q → bothLe P Q q r → bothLe P Q p r := by
    intro x hx y hy z hz h k
    obtain ⟨p,q,rfl⟩ := decomp _ hx
    obtain ⟨a,b,rfl⟩ := decomp _ hy
    obtain ⟨c,d,rfl⟩ := decomp _ hz
    obtain ⟨h1,h2⟩ := (bothRead P Q p a q b).mp h
    obtain ⟨k1,k2⟩ := (bothRead P Q a c b d).mp k
    exact (bothRead P Q p c q d).mpr ⟨P.trans (p := p) (q := a) (r := c) h1 k1,
      Q.trans (p := q) (q := b) (r := d) h2 k2⟩
  refine ⟨orderIn U hc m re tr,rfl,fun p a q b => ?_⟩
  have h := pair_mem_prod.mpr ⟨p.property,q.property⟩
  have k := pair_mem_prod.mpr ⟨a.property,b.property⟩
  exact ⟨fun t => (bothRead P Q p a q b).mp (rel_mem.mp t).2.2,
    fun t => rel_mem.mpr ⟨h,k,(bothRead P Q p a q b).mpr t⟩⟩

variable {P Q} {R : InternalForcing M} (B : GroundZF M) (h : IsProduct P Q R)
    {X : ZFSet.{u}}

include B h in
theorem product_names (hx : X ∈ M) :
    ∃ σ τ, σ ∈ M ∧ τ ∈ M ∧ HereditaryName R σ ∧ HereditaryName R τ ∧
      ∀ {G : Set R.Conditions}, Generic R G → val R G σ ⊆ X ∧ val R G τ ⊆ X ∧ ∀ x ∈ X,
        (x ∈ val R G σ ↔ ∃ p ∈ h.left G, x ∈ p.val) ∧
        (x ∈ val R G τ ↔ ∃ q ∈ h.right G, x ∈ q.val) := by
  let U := ground_space R B
  have hv := two P.carrier_mem Q.carrier_mem
  have v := (hv.cons R.carrier_mem).cons hx
  let L (x y : ZFSet.{u}) := ∃ p ∈ P.carrier, ∃ q ∈ Q.carrier, y = pair p q ∧ x ∈ p
  let J (x y : ZFSet.{u}) := ∃ p ∈ P.carrier, ∃ q ∈ Q.carrier, y = pair p q ∧ x ∈ q
  have hl : relation X R.carrier L ∈ M :=
    relation_mem U hx R.carrier_mem hv (Test.someIn U (parameter v 2).up.up
      (Test.someIn U (parameter v 3).up.up.up
        ((Test.pairIs U Slot.new.up Slot.new Slot.new.up.up).and (Test.mem Slot.new.up.up.up Slot.new.up))))
  have hj : relation X R.carrier J ∈ M :=
    relation_mem U hx R.carrier_mem hv (Test.someIn U (parameter v 2).up.up
      (Test.someIn U (parameter v 3).up.up.up
        ((Test.pairIs U Slot.new.up Slot.new Slot.new.up.up).and (Test.mem Slot.new.up.up.up Slot.new))))
  obtain ⟨σ,hs⟩ := read_set R B hx hl
  obtain ⟨τ,ht⟩ := read_set R B hx hj
  refine ⟨σ,τ,hs.1,ht.1,hs.2.1,ht.2.1,fun {G} g => ⟨fun z hz => ((hs.2.2 g z).mp hz).1,
    fun z hz => ((ht.2.2 g z).mp hz).1,fun x hxx => ?_⟩⟩
  rw [hs.2.2 g,ht.2.2 g,and_iff_right hxx,and_iff_right hxx]
  constructor
  · constructor
    · rintro ⟨r,hr,he⟩
      obtain ⟨_,_,p,hp,q,hq,e,k⟩ := rel_mem.mp he
      have eq : r = h.pack ⟨_,hp⟩ ⟨_,hq⟩ := Subtype.ext e
      exact ⟨⟨_,hp⟩,⟨⟨_,hq⟩,eq ▸ hr⟩,k⟩
    rintro ⟨p,⟨q,hq⟩,k⟩
    exact ⟨_,hq,rel_mem.mpr ⟨hxx,(h.pack p q).property,_,p.property,_,q.property,rfl,k⟩⟩
  constructor
  · rintro ⟨r,hr,he⟩
    obtain ⟨_,_,p,hp,q,hq,e,k⟩ := rel_mem.mp he
    have eq : r = h.pack ⟨_,hp⟩ ⟨_,hq⟩ := Subtype.ext e
    exact ⟨⟨_,hq⟩,⟨⟨_,hp⟩,eq ▸ hr⟩,k⟩
  rintro ⟨q,⟨p,hp⟩,k⟩
  exact ⟨_,hp,rel_mem.mpr ⟨hxx,(h.pack p q).property,_,p.property,_,q.property,rfl,k⟩⟩

end IU1634.Internal
