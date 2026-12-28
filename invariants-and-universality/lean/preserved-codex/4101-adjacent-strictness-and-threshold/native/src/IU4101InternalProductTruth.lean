import IU4101InternalCollapseProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4101CodedForce
universe u
variable {V : Type u} [Membership V V]

def PullFirst (P Q U z : V) : Prop :=
  ∃ p q : V, p ∈ P ∧ q ∈ Q ∧ pair z p q ∧ p ∈ U

theorem pull_first_exists (H : ZF V) {P Q W : V}
    (prod : ∀ z, z ∈ W ↔ ProductRow P Q z) (U : V) :
    ∃ Z : V, ∀ z, z ∈ Z ↔ PullFirst P Q U z := by
  obtain ⟨Z,hZ⟩ := sep H W (PullFirst P Q U)
    (ex (ex (both (.mem 1 3) (both (.mem 0 4) (both (pairF 2 1 0) (.mem 1 5))))))
    (push P (push Q fun _ => U))
    (by intros; simp only [PullFirst,exS,andS,sat,pairS,push])
  refine ⟨Z,fun z => (hZ z).trans ⟨And.right,fun h => ⟨(prod z).mpr ?_,h⟩⟩⟩
  obtain ⟨p,q,hp,hq,hz,_⟩ := h
  exact ⟨p,q,hp,hq,hz⟩

theorem pull_first_read {P Q U Z z p q : V}
    (recv : ∀ y, y ∈ Z ↔ PullFirst P Q U y)
    (hp : p ∈ P) (hq : q ∈ Q) (hz : pair z p q) : z ∈ Z ↔ p ∈ U := by
  constructor
  · intro h
    obtain ⟨p',q',_,_,hz',pu⟩ := (recv z).mp h
    exact ((pairInj hz hz').1).symm ▸ pu
  · intro pu
    exact (recv z).mpr ⟨p,q,hp,hq,hz,pu⟩

theorem pull_first_neg (H : ZF V) {P Q W G A U Z N L : V}
    (prod : ∀ z, z ∈ W ↔ ProductRow P Q z)
    (po : ∀ u v, Below G u v ↔ ProductBelow P Q u v)
    (ord : ∀ q p, Below A q p ↔ q ∈ P ∧ p ∈ P ∧ sub p q)
    (zdef : ∀ z, z ∈ Z ↔ PullFirst P Q U z)
    (ndef : ∀ p, p ∈ N ↔ Neg P A U p)
    (ldef : ∀ z, z ∈ L ↔ PullFirst P Q N z) :
    ∀ z, z ∈ L ↔ Neg W G Z z := by
  intro z
  constructor
  · intro l
    obtain ⟨p,q,hp,hq,hz,pn⟩ := (ldef z).mp l
    refine ⟨(prod z).mpr ⟨p,q,hp,hq,hz⟩,fun t _ tz tu => ?_⟩
    obtain ⟨r,s,p',q',hr,hs,hp',_,tr,zp,extend,_⟩ := (po t z).mp tz
    obtain ⟨rfl,rfl⟩ := pairInj hz zp
    exact ((ndef p).mp pn).2 r hr ((ord r p).mpr ⟨hr,hp',extend⟩)
      ((pull_first_read zdef hr hs tr).mp tu)
  · rintro ⟨zw,zneg⟩
    obtain ⟨p,q,hp,hq,hz⟩ := (prod z).mp zw
    refine (ldef z).mpr ⟨p,q,hp,hq,hz,(ndef p).mpr ⟨hp,?_⟩⟩
    intro r hr rr ru
    obtain ⟨t,tr⟩ := pairExists H r q
    exact zneg t ((prod t).mpr ⟨r,q,hr,hq,tr⟩)
      ((po t z).mpr ⟨r,q,p,q,hr,hq,hp,hq,tr,hz,((ord r p).mp rr).2.2,fun _ h => h⟩)
      ((pull_first_read zdef hr hq tr).mpr ru)

theorem pull_first_regularization (H : ZF V) {P Q W G A U Z K Y : V}
    (prod : ∀ z, z ∈ W ↔ ProductRow P Q z)
    (po : ∀ u v, Below G u v ↔ ProductBelow P Q u v)
    (ord : ∀ q p, Below A q p ↔ q ∈ P ∧ p ∈ P ∧ sub p q)
    (zdef : ∀ z, z ∈ Z ↔ PullFirst P Q U z)
    (kdef : ∀ p, p ∈ K ↔ p ∈ P ∧ ∀ q : V, q ∈ P → Below A q p →
      ∃ r : V, r ∈ P ∧ Below A r q ∧ r ∈ U)
    (ydef : ∀ z, z ∈ Y ↔ PullFirst P Q K z) :
    ∀ t, t ∈ Y ↔ t ∈ W ∧ ∀ t' : V, t' ∈ W → Below G t' t →
      ∃ s : V, s ∈ W ∧ Below G s t' ∧ s ∈ Z := by
  intro t
  constructor
  · intro tY
    obtain ⟨p,q,hp,hq,pt,pk⟩ := (ydef t).mp tY
    refine ⟨(prod t).mpr ⟨p,q,hp,hq,pt⟩,fun t' _ h => ?_⟩
    obtain ⟨a,b,p',q',ha,hb,_,_,aTag,pt',ap,_⟩ := (po _ _).mp h
    obtain ⟨rfl,rfl⟩ := pairInj pt pt'
    obtain ⟨r,hr,ra,ru⟩ := ((kdef p).mp pk).2 a ha ((ord a p).mpr ⟨ha,hp,ap⟩)
    obtain ⟨s,hs⟩ := pairExists H r b
    exact ⟨s,(prod s).mpr ⟨r,b,hr,hb,hs⟩,
      (po s t').mpr ⟨r,b,a,b,hr,hb,ha,hb,hs,aTag,((ord r a).mp ra).2.2,fun _ e => e⟩,
      (pull_first_read zdef hr hb hs).mpr ru⟩
  · rintro ⟨tW,tD⟩
    obtain ⟨p,q,hp,hq,tp⟩ := (prod t).mp tW
    refine (ydef t).mpr ⟨p,q,hp,hq,tp,(kdef p).mpr ⟨hp,?_⟩⟩
    intro a ha ap
    obtain ⟨t',qta⟩ := pairExists H a q
    obtain ⟨s,_,st',sZ⟩ := tD t' ((prod t').mpr ⟨a,q,ha,hq,qta⟩)
      ((po t' t).mpr ⟨a,q,p,q,ha,hq,hp,hq,qta,tp,((ord a p).mp ap).2.2,fun _ e => e⟩)
    obtain ⟨r,b,a',q',hr,hb,_,_,srb,t'a,ra,_⟩ := (po s t').mp st'
    obtain ⟨rfl,rfl⟩ := pairInj qta t'a
    exact ⟨r,hr,(ord r a).mpr ⟨hr,ha,ra⟩,(pull_first_read zdef hr hb srb).mp sZ⟩

end IU4101InternalCollapse
