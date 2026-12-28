import IU4101InternalCollapse
import IU4101CodedForce
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4101CodedForce
universe u
variable {V : Type u} [Membership V V]

def ProductRow (P Q u : V) : Prop :=
  ∃ p q : V, p ∈ P ∧ q ∈ Q ∧ pair u p q

theorem condition_product (H : ZF V) (P Q : V) :
    ∃ Z : V, ∀ u, u ∈ Z ↔ ProductRow P Q u := by
  obtain ⟨B,hB⟩ := pairBound H P Q
  obtain ⟨Z,hZ⟩ := sep H B (ProductRow P Q)
    (ex (ex (both (.mem 1 3) (both (.mem 0 4) (pairF 2 1 0)))))
    (push P fun _ => Q)
    (by intros; simp only [ProductRow,exS,andS,sat,pairS,push])
  exact ⟨Z,fun u => (hZ u).trans ⟨And.right,fun h => by
    obtain ⟨p,q,hp,hq,hu⟩ := h
    exact ⟨hB p q u hp hq hu,p,q,hp,hq,hu⟩⟩⟩

def OrderPair (P z : V) : Prop :=
  ∃ q p : V, q ∈ P ∧ p ∈ P ∧ pair z q p ∧ sub p q

theorem order_exists (H : ZF V) (P : V) :
    ∃ G : V, (∀ q p : V, Below G q p ↔ q ∈ P ∧ p ∈ P ∧ sub p q) ∧ Frame P G := by
  obtain ⟨Z,hZ⟩ := condition_product H P P
  obtain ⟨G,hG⟩ := sep H Z (OrderPair P)
    (ex (ex (both (.mem 1 3) (both (.mem 0 3) (both (pairF 2 1 0) (subF 0 1))))))
    (fun _ => P)
    (by intros; simp only [OrderPair,exS,andS,sat,pairS,subS,push])
  have ev (q p : V) : Below G q p ↔ q ∈ P ∧ p ∈ P ∧ sub p q := by
    constructor
    · rintro ⟨z,zg,zz⟩
      obtain ⟨_,q',p',hq,hp,pp,hs⟩ := (hG z).mp zg
      obtain ⟨rfl,rfl⟩ := pairInj zz pp
      exact ⟨hq,hp,hs⟩
    · rintro ⟨hq,hp,hs⟩
      obtain ⟨z,zz⟩ := pairExists H q p
      exact ⟨z,(hG z).mpr ⟨(hZ z).mpr ⟨q,p,hq,hp,zz⟩,q,p,hq,hp,zz,hs⟩,zz⟩
  exact ⟨G,ev,fun p pp => (ev p p).mpr ⟨pp,pp,fun _ h => h⟩,
    fun r q p rp qp pp rq qp' => (ev r p).mpr
      ⟨rp,pp,fun x hx => ((ev r q).mp rq).2.2 x (((ev q p).mp qp').2.2 x hx)⟩⟩

theorem domain_cover_exists (H : ZF V) (P n : V) :
    ∃ D : V, ∀ q, q ∈ D ↔ q ∈ P ∧ ∃ y, val q n y := by
  exact sep H P (fun q => ∃ y, val q n y) (ex (valF 1 2 0))
    (fun _ => n) (by intros; simp only [exS,valS,push])

theorem range_cover_exists (H : ZF V) (P y : V) :
    ∃ D : V, ∀ q, q ∈ D ↔ q ∈ P ∧ ∃ n, val q n y := by
  exact sep H P (fun q => ∃ n, val q n y) (ex (valF 1 0 2))
    (fun _ => y) (by intros; simp only [exS,valS,push])

theorem collapse_union (H : ZF V) {w A F : V} (hw : omega w)
    (legal : ∀ p : V, p ∈ F → Condition w A p)
    (directed : ∀ p q : V, p ∈ F → q ∈ F → ∃ r, r ∈ F ∧ sub p r ∧ sub q r)
    (domain_hits : ∀ n : V, n ∈ w → ∃ p y, p ∈ F ∧ val p n y)
    (range_hits : ∀ x : V, x ∈ A → ∃ p n, p ∈ F ∧ val p n x) :
    ∃ g : V, maps g w A ∧ ∀ x : V, x ∈ A → ∃ n, val g n x := by
  obtain ⟨g,hg⟩ := H.2.2.2.2.1 F
  have reads (n x : V) : val g n x ↔ ∃ p : V, p ∈ F ∧ val p n x := by
    constructor
    · rintro ⟨z,hz,zz⟩
      obtain ⟨p,pF,zp⟩ := (hg z).mp hz
      exact ⟨p,pF,z,zp,zz⟩
    · rintro ⟨p,pF,z,zp,zz⟩
      exact ⟨z,(hg z).mpr ⟨p,pF,zp⟩,zz⟩
  refine ⟨g,⟨?_,?_⟩,fun x hx => ?_⟩
  · intro z hz
    obtain ⟨p,pF,zp⟩ := (hg z).mp hz
    obtain ⟨k,kw,mp⟩ := legal p pF
    obtain ⟨n,y,nk,yA,zz⟩ := mp.1 z zp
    exact ⟨n,y,(omegaOrd H hw).1 k kw n nk,yA,zz⟩
  · intro n nw
    obtain ⟨p,y,pF,py⟩ := domain_hits n nw
    refine ⟨y,fun x => ⟨fun hgx => ?_,fun e => (reads n x).mpr ⟨p,pF,e.symm ▸ py⟩⟩⟩
    obtain ⟨q,qF,qx⟩ := (reads n x).mp hgx
    obtain ⟨r,rF,pr,qr⟩ := directed p q pF qF
    obtain ⟨_,_,mr⟩ := legal r rF
    exact unique mr (valSub qr qx) (valSub pr py)
  · obtain ⟨p,n,pF,hp⟩ := range_hits x hx
    exact ⟨n,(reads n x).mpr ⟨p,pF,hp⟩⟩


def ProductBelow (P Q u v : V) : Prop :=
  ∃ p q r s : V, p ∈ P ∧ q ∈ Q ∧ r ∈ P ∧ s ∈ Q ∧
    pair u p q ∧ pair v r s ∧ sub r p ∧ sub s q

def ProductBelowF (P Q u v : Nat) : F :=
  ex (ex (ex (ex (both (.mem 3 (P+4))
    (both (.mem 2 (Q+4)) (both (.mem 1 (P+4)) (both (.mem 0 (Q+4))
      (both (pairF (u+4) 3 2) (both (pairF (v+4) 1 0)
        (both (subF 1 3) (subF 0 2)))))))))))

theorem productBelowS (env : Nat → V) (P Q u v : Nat) :
    sat (ProductBelowF P Q u v) env ↔ ProductBelow (env P) (env Q) (env u) (env v) := by
  simp only [ProductBelowF,ProductBelow,exS,andS,sat,subS,pairS,push]

theorem product_order_exists (H : ZF V) (P Q : V) :
    ∃ W G : V, (∀ u, u ∈ W ↔ ProductRow P Q u) ∧
      (∀ u v, Below G u v ↔ ProductBelow P Q u v) ∧ Frame W G := by
  obtain ⟨W,hW⟩ := condition_product H P Q
  obtain ⟨C,hC⟩ := condition_product H W W
  obtain ⟨G,hG⟩ := sep H C (fun z => ∃ u v, pair z u v ∧ ProductBelow P Q u v)
    (ex (ex (both (pairF 2 1 0) (ProductBelowF 3 4 1 0))))
    (push P fun _ => Q)
    (by intros; simp only [exS,andS,pairS,productBelowS,push])
  have read (u v : V) : Below G u v ↔ ProductBelow P Q u v := by
    constructor
    · rintro ⟨z,zG,zz⟩
      obtain ⟨_,x,y,p,h⟩ := (hG z).mp zG
      obtain ⟨rfl,rfl⟩ := pairInj zz p
      exact h
    · rintro ⟨p,q,r,s,hp,hq,hr,hs,up,vs,rp,sq⟩
      obtain ⟨z,zz⟩ := pairExists H u v
      exact ⟨z,(hG z).mpr ⟨(hC z).mpr
        ⟨u,v,(hW u).mpr ⟨p,q,hp,hq,up⟩,(hW v).mpr ⟨r,s,hr,hs,vs⟩,zz⟩,
        u,v,zz,p,q,r,s,hp,hq,hr,hs,up,vs,rp,sq⟩,zz⟩
  refine ⟨W,G,hW,read,?_⟩
  constructor
  · intro z hz
    obtain ⟨p,q,hp,hq,zpq⟩ := (hW z).mp hz
    exact (read z z).mpr ⟨p,q,p,q,hp,hq,hp,hq,zpq,zpq,
      fun _ h => h,fun _ h => h⟩
  · intro x y z _ _ _ xy yz
    obtain ⟨p,q,r,s,hp,hq,_,_,hxp,hyr,rp,sq⟩ := (read x y).mp xy
    obtain ⟨r',s',u,v,_,_,hu,hv,hyr',hzu,ur,vs⟩ := (read y z).mp yz
    obtain ⟨rfl,rfl⟩ := pairInj hyr hyr'
    exact (read x z).mpr ⟨p,q,u,v,hp,hq,hu,hv,hxp,hzu,
      fun i hi => rp i (ur i hi),fun i hi => sq i (vs i hi)⟩

end IU4101InternalCollapse
