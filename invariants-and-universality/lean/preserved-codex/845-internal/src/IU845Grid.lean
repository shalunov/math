import IU845Code
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {b : Base M}
open Localization
noncomputable section
variable {A B C o m : M} {x y z : Fr b}

theorem Fr.gap (l : x < y) : ∃ d, 0 < d ∧ x + d = y := by
  obtain ⟨d,e⟩ := exists_add_of_le l.le
  exact ⟨d,(Fr.nn d).lt_of_ne (fun h => l.ne (by rw [e,← h,add_zero])),e.symm⟩

theorem Fr.step (p : 0 < x) : ∃ d : Den b, mk 1 d < x := by
  obtain ⟨v,vp,l⟩ := Fr.mid p
  obtain ⟨_,a,d,_,rfl⟩ := codeEx v
  have le : (1 : N b) ≤ a := N.sl (Fr.mp.mp vp)
  exact ⟨d,lt_of_le_of_lt (Fr.same.mpr le) l⟩

/-- The grid of a fixed internal denominator has a first omitted
numerator, by Separation and Foundation inside the structure. -/
theorem Good.grid (h : Good b A) (ne : ¬ EmptySet A) (p : 0 < x) :
    ∃ l u : Fr b, Has A l ∧ ¬ Has A u ∧ u < l+x := by
  obtain ⟨d,small⟩ := Fr.step p
  let P (i : M) := ¬ ∃ t, t ∈ₘ A ∧ OP i d.val.val t
  have dp : D (fun v : Fin 1 → M => P (v 0)) := by
    unfold P
    by_formula
  obtain ⟨S,s⟩ := b.Z.sep b.w P dp
  have out (i : N b) : i.val ∈ₘ S ↔ ¬ Has A (mk i d) := by
    rw [s i.val,and_iff_right i.mem]
    apply not_congr
    constructor
    · exact fun ⟨t,ta,e⟩ => ⟨t,ta,i,d,e,rfl⟩
    · intro t
      obtain ⟨r,op⟩ := b.Z.hasOP i.val d.val.val
      exact ⟨r,(h.iff (x := mk i d) ⟨i,d,op,rfl⟩).mpr t,op⟩
  have ds := (out d.val).mpr fun e => lt_irrefl _ ((Fr.toOne _ _).mp (h.lt e))
  obtain ⟨i,is',min'⟩ := b.Z.regular S ⟨_,ds⟩
  let n : N b := ⟨i,((s i).mp is').1⟩
  have ns := (out n).mp is'
  rcases N.pred n with e|⟨k,e⟩
  · obtain ⟨v,t,u⟩ := h.some ne
    rw [e,mk_zero] at ns
    exact (ns (h.down t u.le)).elim
  · have kn : k < n := e.symm ▸ N.ls k
    have hk : Has A (mk k d) := Classical.byContradiction fun bad => min' k.val kn ((out k).mpr bad)
    refine ⟨mk k d,mk n d,hk,ns,?_⟩
    rw [e,← N.sone,← add_mk_self]
    exact add_lt_add_right small _

def Lower (m A : M) (q : Fr b) := ∀ r : Fr b, Has m r → Has A (q*r)
def Scale (m A : M) (p : Fr b) := ∃ q : Fr b, p < q ∧ q < 1 ∧ Lower m A q

theorem Good.noExpand (hm : Good b m) (ne : ¬ EmptySet m)
    (e : Lower m m x) : x ≤ 1 := by
  by_contra! l
  obtain ⟨v,t,vp⟩ := hm.some ne
  obtain ⟨d,dp,hd⟩ := Fr.gap l
  obtain ⟨a,c,ha,hc,l'⟩ := hm.grid ne (Fr.mulPos dp vp)
  have av : Has m (max a v) := (le_total a v).elim
    (fun g => (max_eq_right g).symm ▸ t) (fun g => (max_eq_left g).symm ▸ ha)
  apply hc
  apply hm.down (e _ av)
  rw [← hd,add_mul,one_mul]
  exact le_trans l'.le (add_le_add (le_max_left _ _)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) dp.le))

theorem Good.ratio (hm : Good b m) (ha : Good b A) (ho : One b.w o) (p : M) (c : Code p x) :
    RatioMem b.w o m A p ↔ Scale m A x := by
  constructor
  · rintro ⟨po,e|⟨q,qo,l,h⟩⟩
    · subst A
      obtain ⟨v,xv,v1⟩ := Fr.mid (c.frac.mp ((ho p).mp po))
      refine ⟨v,xv,v1,fun r hr => hm.down hr ?_⟩
      exact (mul_le_mul_of_nonneg_right v1.le (Fr.nn r)).trans (one_mul _).le
    · obtain ⟨y,cy⟩ := codeFrac b ((ho q).mp qo)
      refine ⟨y,(c.less cy).mp l,cy.frac.mp ((ho q).mp qo),?_⟩
      rintro r ⟨u,um,cu⟩
      obtain ⟨t,ta,prod⟩ := h u um
      obtain ⟨z,cz⟩ := codeFrac b (ha.1 _ ta)
      exact ha.down ⟨t,ta,cz⟩ ((cy.prod cu cz).mp prod).le
  · rintro ⟨y,l,lt,e⟩
    obtain ⟨q,cy⟩ := codeEx y
    refine ⟨(ho p).mpr (c.frac.mpr (l.trans lt)),.inr
      ⟨q,(ho q).mpr (cy.frac.mpr lt),(c.less cy).mpr l,?_⟩⟩
    intro u um
    obtain ⟨r,cu⟩ := codeFrac b (hm.1 _ um)
    obtain ⟨z,⟨t,ta,ct⟩,g⟩ := ha.round (e r ⟨u,um,cu⟩)
    exact ⟨t,ta,(cy.prod cu ct).mpr g⟩

theorem Good.scaled (hm : Good b m) (ha : Good b A) (ho : One b.w o)
    (h : Ratio b.w o m A B) : Good b B ∧ ∀ r : Fr b, Has B r ↔ Scale m A r := by
  have e : ∀ p, ∀ x : Fr b, Code p x → (p ∈ₘ B ↔ Scale m A x) :=
    fun p _ c => (h p).trans (hm.ratio ha ho p c)
  have bound : ∀ p, p ∈ₘ B → Frac b.w p := fun p hp => (ho p).mp ((h p).mp hp).1
  refine ⟨⟨bound,?_⟩,?_⟩
  · intro p hp
    obtain ⟨x,c⟩ := codeFrac b hp
    rw [e p x c]
    constructor
    · rintro ⟨q,l,u,k⟩
      obtain ⟨v,lv,vq⟩ := Fr.mid l
      obtain ⟨t,cv⟩ := codeEx v
      exact ⟨t,(e t v cv).mpr ⟨q,vq,u,k⟩,(c.less cv).mpr lv⟩
    · rintro ⟨q,qb,l⟩
      obtain ⟨y,d⟩ := codeFrac b (bound _ qb)
      obtain ⟨r,t,u,k⟩ := (e q y d).mp qb
      exact ⟨r,((c.less d).mp l).trans t,u,k⟩
  · intro r
    constructor
    · exact fun ⟨p,pm,cp⟩ => (e p r cp).mp pm
    · obtain ⟨p,cp⟩ := codeEx r
      exact fun t => ⟨p,(e p r cp).mpr t,cp⟩

theorem Good.transfer (hm : Good b m) (ha : Good b A) (ho : One b.w o)
    (h : Ratio b.w o m A B) : Sub A B := by
  intro p pa
  obtain ⟨x,c⟩ := codeFrac b (ha.1 _ pa)
  obtain ⟨y,hy,l⟩ := ha.round (x := x) ⟨p,pa,c⟩
  apply (h p).mpr
  apply (hm.ratio ha ho p c).mpr
  refine ⟨y,l,ha.lt hy,fun r hr => ha.down hy ?_⟩
  exact (mul_le_mul_of_nonneg_left (hm.lt hr).le (Fr.nn y)).trans (mul_one _).le
end
end IU845
