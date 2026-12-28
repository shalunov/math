import IU4101InternalGroundTrace
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4101CodedForce
universe u
variable {V : Type u} [Membership V V]

def MaskAtom (b : Prop) (k n p q : V) : Prop :=
  ∃ S x : V, val p k S ∧ val q n x ∧ (x ∈ S ↔ b)

theorem maskAtom_refine {k n p q r s : V} {b : Prop}
    (pr : sub p r) (qs : sub q s) :
    MaskAtom b k n p q → MaskAtom b k n r s := by
  rintro ⟨S,x,ps,qx,bit⟩
  exact ⟨S,x,valSub pr ps,valSub qs qx,bit⟩

theorem maskAtom_consistent {w K A k n p q : V}
    (legalP : Condition w K p) (legalQ : Condition w A q) :
    MaskAtom True k n p q → MaskAtom False k n p q → False := by
  obtain ⟨_,_,pg⟩ := legalP
  obtain ⟨_,_,qg⟩ := legalQ
  rintro ⟨S,x,ps,qx,yes⟩ ⟨T,y,pt,qy,no⟩
  have e := unique pg pt ps
  have f := unique qg qy qx
  subst T
  subst y
  exact no.mp (yes.mpr trivial)

def ProductMaskAtom (P Q k n t : V) : Prop :=
  ∃ p q : V, p ∈ P ∧ q ∈ Q ∧ pair t p q ∧
    (MaskAtom True k n p q ∨ MaskAtom False k n p q)

def maskAtomF (k n p q : Nat) (yes : Bool) : IU4102.F :=
  ex (ex (both (valF (p+2) (k+2) 1) (both (valF (q+2) (n+2) 0)
    (if yes then .mem 0 1 else .imp (.mem 0 1) .bot))))

theorem maskAtomS (s : Nat → V) (k n p q : Nat) (yes : Bool) :
    sat (maskAtomF k n p q yes) s ↔ MaskAtom (yes = true) (s k) (s n) (s p) (s q) := by
  cases yes <;> simp [maskAtomF,MaskAtom,exS,andS,valS,sat,push]

def productMaskAtomF (P Q k n t : Nat) : IU4102.F :=
  ex (ex (both (.mem 1 (P+2)) (both (.mem 0 (Q+2)) (both (pairF (t+2) 1 0)
    (alt (maskAtomF (k+2) (n+2) 1 0 true) (maskAtomF (k+2) (n+2) 1 0 false))))))

theorem productMaskAtomS (s : Nat → V) (P Q k n t : Nat) :
    sat (productMaskAtomF P Q k n t) s ↔ ProductMaskAtom (s P) (s Q) (s k) (s n) (s t) := by
  have fb : (false = true) = False := propext ⟨Bool.false_ne_true,False.elim⟩
  simp only [productMaskAtomF,ProductMaskAtom,exS,andS,orS,sat,pairS,maskAtomS,push,fb]

theorem product_mask_decision (H : ZF V) {w K A k n P Q W G SK a : V}
    (hw : omega w) (kw : k ∈ w) (nw : n ∈ w) (sk : SK ∈ K) (aa : a ∈ A)
    (pName : ∀ p : V, p ∈ P ↔ Condition w K p)
    (qName : ∀ q : V, q ∈ Q ↔ Condition w A q)
    (prod : ∀ t : V, t ∈ W ↔ ProductRow P Q t)
    (order : ∀ t u : V, Below G t u ↔ ProductBelow P Q t u) :
    ∃ D : V, Dense W G D ∧ (∀ t : V, t ∈ D ↔ ProductMaskAtom P Q k n t) ∧
      (∀ t u : V, t ∈ D → Below G u t → u ∈ D) := by
  classical
  obtain ⟨D,hD⟩ := sep H W (ProductMaskAtom P Q k n)
    (productMaskAtomF 1 2 3 4 0)
    (push P (push Q (push k fun _ => n)))
    (by intros; simp only [productMaskAtomS,push])
  have dr (t : V) : t ∈ D ↔ ProductMaskAtom P Q k n t := by
    refine (hD t).trans ⟨And.right,fun d => ⟨(prod t).mpr ?_,d⟩⟩
    obtain ⟨p,q,hp,hq,hpq,_⟩ := d
    exact ⟨p,q,hp,hq,hpq⟩
  refine ⟨D,?_,dr,?_⟩
  · intro t tw
    obtain ⟨p,q,hp,hq,pq⟩ := (prod t).mp tw
    obtain ⟨r,rleg,pr,S,rs⟩ := dense_domain H hw ((pName p).mp hp) kw sk
    obtain ⟨s,sleg,qs,x,sx⟩ := dense_domain H hw ((qName q).mp hq) nw aa
    have hr := (pName r).mpr rleg
    have hs := (qName s).mpr sleg
    obtain ⟨u,up⟩ := pairExists H r s
    have dec : MaskAtom True k n r s ∨ MaskAtom False k n r s := by
      by_cases hh : x ∈ S
      · exact .inl ⟨S,x,rs,sx,⟨fun _ => trivial,fun _ => hh⟩⟩
      · exact .inr ⟨S,x,rs,sx,⟨hh,False.elim⟩⟩
    exact ⟨u,(prod u).mpr ⟨r,s,hr,hs,up⟩,
      (order u t).mpr ⟨r,s,p,q,hr,hs,hp,hq,up,pq,pr,qs⟩,
      (dr u).mpr ⟨r,s,hr,hs,up,dec⟩⟩
  · intro t u td ut
    obtain ⟨p,q,_,_,tp,decision⟩ := (dr t).mp td
    obtain ⟨r,s,p',q',hr,hs,_,_,ur,tp',pr,qs⟩ := (order u t).mp ut
    obtain ⟨rfl,rfl⟩ := pairInj tp tp'
    exact (dr u).mpr ⟨r,s,hr,hs,ur,
      decision.elim (fun x => .inl (maskAtom_refine pr qs x))
        (fun x => .inr (maskAtom_refine pr qs x))⟩


theorem product_realized_mask_atom {w P Q W G F f g k n S M : V}
    (order : ∀ t u : V, Below G t u ↔ ProductBelow P Q t u)
    (fil : DirectedFilter W G F)
    {A K : V} (fm : maps f w K) (gm : maps g w A)
    (fread : ∀ i x : V, val f i x ↔ ∃ t p q : V, t ∈ F ∧ pair t p q ∧ val p i x)
    (gread : ∀ i x : V, val g i x ↔ ∃ t p q : V, t ∈ F ∧ pair t p q ∧ val q i x)
    (value : val f k S) (mask : MaskFor w g S M) :
    n ∈ M ↔ ∃ t p q : V, t ∈ F ∧ pair t p q ∧ MaskAtom True k n p q := by
  constructor
  · intro mn
    obtain ⟨_,x,nx,xS⟩ := (mask n).mp mn
    obtain ⟨t,p,q,tf,tp,pS⟩ := (fread k S).mp value
    obtain ⟨u,p',q',uf,up,qx⟩ := (gread n x).mp nx
    obtain ⟨v,vf,vt,vu⟩ := fil.2 t u tf uf
    obtain ⟨a,b,p1,q1,_,_,_,_,vp,tp',p1a,_⟩ := (order v t).mp vt
    obtain ⟨a',b',p2,q2,_,_,_,_,vp',up',_,q2b⟩ := (order v u).mp vu
    obtain ⟨rfl,rfl⟩ := pairInj tp tp'
    obtain ⟨rfl,rfl⟩ := pairInj up up'
    obtain ⟨rfl,rfl⟩ := pairInj vp vp'
    exact ⟨v,a,b,vf,vp,S,x,valSub p1a pS,valSub q2b qx,⟨fun _ => trivial,fun _ => xS⟩⟩
  · rintro ⟨t,p,q,tf,tp,S',x,pS,qx,pos⟩
    have fS' := (fread k S').mpr ⟨t,p,q,tf,tp,pS⟩
    have gx := (gread n x).mpr ⟨t,p,q,tf,tp,qx⟩
    have e := unique fm fS' value
    subst S'
    exact (mask n).mpr ⟨(typed gm gx).1,x,gx,pos.mpr trivial⟩

end IU4101InternalCollapse
