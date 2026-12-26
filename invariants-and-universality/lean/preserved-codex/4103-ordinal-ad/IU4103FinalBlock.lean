import IU4103Blocks
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}

def lastBase (t b : V) := b ∈ t ∧ endpoint t b ∧
  ∀ x, x ∈ t → sub b x → ∀ d, tail b t d → tail x t d

def endpointF (a q : Nat) : F :=
  (ex (both (tailF (q+1) (a+1) 0) (.all (.imp (.mem 0 (q+2)) (.imp (tailF 0 (a+2) 1) (.bot))))))

theorem endpointS (env : Nat → V) (a q : Nat) :
    sat (endpointF a q) env ↔ endpoint (env a) (env q) := by
  simp only [endpointF,endpoint,Not,exS,andS,tailS,sat,push]

def lastBaseF (t b : Nat) : F :=
  (both (.mem b t) (both (endpointF t b) (.all (.imp (.mem 0 (t+1)) (.imp (subF (b+1) 0) (.all (.imp (tailF (b+2) (t+2) 0) (tailF 1 (t+2) 0))))))))

theorem lastBaseS (env : Nat → V) (t b : Nat) :
    sat (lastBaseF t b) env ↔ lastBase (env t) (env b) := by
  simp only [lastBaseF,lastBase,andS,sat,endpointS,subS,tailS,push]


theorem lastBaseExists (H : ZF V) (ht : ord t) (h : ¬ void t) : ∃ b, lastBase t b := by
  obtain ⟨u,hu⟩ := adjunction H t t
  obtain ⟨D,e⟩ := sep H u (fun d => ∃ x, x ∈ t ∧ tail x t d)
    (ex (both (.mem 0 2) (tailF 0 2 1))) (fun _ => t)
    (by intro; simp only [exS,andS,sat,tailS,push])
  obtain ⟨x,xt,_⟩ := H.2.1 t h
  obtain ⟨r,p⟩ := tailExists H x ht
  obtain ⟨d,hd,k⟩ := H.2.1 D (fun z =>
    z r ((e r).mpr ⟨(hu r).mpr (lengthLe H ht p),x,xt,p⟩))
  obtain ⟨_,y,yt,l⟩ := (e d).mp hd
  obtain ⟨u',g⟩ := adjunction H y y
  obtain ⟨E,s⟩ := sep H u' (fun z => tail z t d)
    (tailF 0 1 2) (push t (fun _ => d)) (by intro; simp only [tailS,push])
  obtain ⟨b,bE,m⟩ := H.2.1 E (fun v => v y ((s y).mpr ⟨(g y).mpr (.inr rfl),l⟩))
  obtain ⟨bu,bd⟩ := (s b).mp bE
  have ob := ordLe (ordMember ht yt) ((g b).mp bu)
  have by' := subOfLe (ordMember ht yt) ((g b).mp bu)
  have bp : endpoint t b := ⟨d,bd,fun i ib p' =>
    m i ib ((s i).mpr ⟨(g i).mpr (.inl (by' i ib)),p'⟩)⟩
  have bt : b ∈ t := by
    rcases leSub H ob (ordMember ht yt) by' with q|q
    · exact ht.1 y yt b q
    · exact q.symm ▸ yt
  refine ⟨b,bt,bp,?_⟩
  intro z zt bz d' t'
  have dd := tailUnique H t' bd
  subst d'
  obtain ⟨c,zc⟩ := tailExists H z ht
  rcases tailAntitone H bz zc bd with p'|p'
  · exact (k c p' ((e c).mpr ⟨(hu c).mpr (lengthLe H ht zc),z,zt,zc⟩)).elim
  · exact p' ▸ zc

theorem lowerEndpoint (H : ZF V) (ht : ord t) (lb : lastBase t b)
    (oq : ord q) (qt : q ∈ t) (ep : endpoint t q) :
    sub q b ∧ endpoint b q := by
  have ob := ordMember ht lb.1
  obtain ⟨d,r,k⟩ := ep
  have qb : sub q b := by
    rcases compareOrd H oq ob with l|l
    · exact subOfLe ob l
    obtain ⟨e,g⟩ := tailExists H b ht
    exact (k b l (tailUnique H (lb.2.2 q qt (oq.1 _ l) e g) r ▸ g)).elim
  obtain ⟨v,gv⟩ := tailExists H q ob
  exact ⟨qb,v,gv,fun x xq e => k x xq (extendPlateau H oq (ordMember oq xq)
    ob ht qb (subTrans (oq.1 _ xq) qb) (ht.1 _ lb.1) gv e r)⟩
end IU4103
