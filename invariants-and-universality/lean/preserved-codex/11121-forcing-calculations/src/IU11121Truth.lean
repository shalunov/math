import IU11121Meeting

/-! Quotient and full formula induction on the original IU16410 syntax.
This result is about the displayed membership quotient. Its ZFC axioms
require additional arguments. In particular no Mostowski collapse is made. -/
open IU16410 Set
namespace IU11121.Forcing
variable {M : Sets.{0}} {P : Order M} {G : Set M.obj}

def Seen (G : Set M.obj) (R : M.obj → Prop) := ∃ p ∈ G, R p
def Equal (P : Order M) (G : Set M.obj) (x y : M.obj) :=
  Seen G (fun p => Matches P p x y)
def Member (P : Order M) (G : Set M.obj) (x y : M.obj) :=
  Seen G (fun p => InName P p x y)

namespace Generic
variable (h : Generic P G) {a b x y z : M.obj}
include h

theorem meet_below {R : M.obj → Prop} {p : M.obj} (hp : p ∈ G)
    (d : ∃ q ∈ G, DecidesAt P R q)
    (below : ∀ q, Refines P q p → ∃ r, Refines P r q ∧ R r) : Seen G R := by
  obtain ⟨q,hq,hq'|bad⟩ := d
  · exact ⟨q,hq,hq'⟩
  · obtain ⟨s,_,u,v⟩ := h.directed _ hp _ hq
    obtain ⟨r,l,t⟩ := below s u
    exact (bad r (l.trans v) t).elim

theorem equiv : Equivalence (Equal P G) := by
  obtain ⟨p,hp⟩ := h.nonempty
  refine ⟨fun x => ⟨p,hp,.same _ x⟩,?_,?_⟩
  · rintro _ _ ⟨q,hq,e⟩
    exact ⟨q,hq,e.flip⟩
  · rintro _ _ _ ⟨q,hq,e⟩ ⟨r,hr,d⟩
    obtain ⟨s,hs,u,v⟩ := h.directed _ hq _ hr
    exact ⟨s,hs,(e.mono u).chain (d.mono v)⟩

def rel (h : Generic P G) : Setoid M.obj := ⟨Equal P G,h.equiv⟩
abbrev Domain (h : Generic P G) := Quotient h.rel
def name (h : Generic P G) (x : M.obj) : h.Domain := Quotient.mk h.rel x

theorem change_member (e : Equal P G x y) (d : Equal P G a b) (m : Member P G x a) :
    Member P G y b := by
  obtain ⟨p,hp,eq⟩ := d
  obtain ⟨q,hq,w,entry,ex⟩ := m
  obtain ⟨k,hk,ek⟩ := e
  obtain ⟨s,hs,ps,qs⟩ := h.directed _ hp _ hq
  obtain ⟨t,ht,st,kt⟩ := h.directed _ hs _ hk
  let env := push y (fun _ => b)
  have decide : ∃ r ∈ G, DecidesAt P (fun r => InName P r y b) r :=
    h.decide env (.mem 0 1)
  apply h.meet_below ht decide
  intro u ut
  obtain ⟨v,c,vu,cv,wc⟩ := eq.children.1 u w ((ut.trans st).trans ps)
    (entry.mono ((ut.trans st).trans qs))
  have vt := vu.trans ut
  have yx := (ek.mono (vt.trans kt)).flip
  have xw := ex.mono ((vt.trans st).trans qs)
  exact ⟨v,vu,c,cv,(yx.chain xw).chain wc⟩

def mem (h : Generic P G) : h.Domain → h.Domain → Prop :=
  Quotient.lift₂ (Member P G) (fun _ _ _ _ e d =>
    propext ⟨h.change_member e d,h.change_member (h.equiv.symm e) (h.equiv.symm d)⟩)

theorem name_eq : h.name x = h.name y ↔ Equal P G x y := Quotient.eq

theorem members (v : h.Domain) (x : M.obj) :
    h.mem v (h.name x) ↔ ∃ w t, t ∈ G ∧ M.atPair x w t ∧ h.name w = v := by
  refine Quotient.inductionOn v ?_
  intro u
  change Member P G u x ↔ ∃ w t, t ∈ G ∧ M.atPair x w t ∧ h.name w = h.name u
  constructor
  · rintro ⟨p,hp,w,⟨t,l,e⟩,a⟩
    exact ⟨w,t,h.weaker _ hp _ l,e,h.name_eq.mpr ⟨p,hp,a.flip⟩⟩
  · rintro ⟨w,t,ht,e,a⟩
    obtain ⟨p,hp,eq⟩ := h.name_eq.mp a
    obtain ⟨r,hr,pr,tr'⟩ := h.directed _ hp _ ht
    exact ⟨r,hr,w,⟨t,tr',e⟩,(eq.mono pr).flip⟩

theorem imp (s : ℕ → M.obj) (φ ψ : Formula) :
    Seen G (Forces P s (.imp φ ψ)) ↔ (Seen G (Forces P s φ) → Seen G (Forces P s ψ)) := by
  constructor
  · rintro ⟨p,hp,f⟩ ⟨q,hq,g⟩
    obtain ⟨r,hr,rp,rq⟩ := h.directed _ hp _ hq
    apply h.meet_below hr (h.decide s ψ)
    exact fun u ur => f _ (ur.trans rp) (monotone P s φ g (ur.trans rq))
  · intro e
    obtain ⟨p,hp,yes|no⟩ := h.decide s φ
    · obtain ⟨q,hq,f⟩ := e ⟨p,hp,yes⟩
      exact ⟨q,hq,fun r l _ => ⟨r,self l.1,monotone P s ψ f l⟩⟩
    · exact ⟨p,hp,fun r l g => (no r l g).elim⟩

theorem all (s : ℕ → M.obj) (φ : Formula) :
    Seen G (Forces P s (.all φ)) ↔ ∀ x, Seen G (Forces P (push x s) φ) := by
  constructor
  · rintro ⟨p,hp,g⟩ x
    exact h.meet_below hp (h.decide _ _) (g x)
  · intro allx
    obtain ⟨p,hp,⟨x,miss⟩|good⟩ := h.failure s φ
    · obtain ⟨q,hq,f⟩ := allx x
      obtain ⟨r,_,rp,rq⟩ := h.directed _ hp _ hq
      exact (miss r rp (monotone P _ _ f rq)).elim
    · refine ⟨p,hp,?_⟩
      intro x q l
      by_contra bad
      exact good q l ⟨x,fun r u v => bad ⟨r,u,v⟩⟩

theorem truth (s : ℕ → M.obj) (φ : Formula) :
    φ.holds h.mem (h.name ∘ s) ↔ Seen G (Forces P s φ) := by
  induction φ generalizing s with
  | eq => exact h.name_eq
  | mem => exact Iff.rfl
  | bot => exact ⟨False.elim,fun ⟨_,_,m⟩ => m⟩
  | imp p q ih jh => exact (imp_congr (ih s) (jh s)).trans (h.imp s p q).symm
  | all p ih =>
    have e (x : M.obj) : p.holds h.mem (push (h.name x) (h.name ∘ s)) ↔
        Seen G (Forces P (push x s) p) := by
      rw [← ih,show h.name ∘ push x s = push (h.name x) (h.name ∘ s) by
        funext i; cases i <;> rfl]
    apply Iff.trans _ (h.all s p).symm
    constructor
    · exact fun a x => (e x).mp (a _)
    · intro a y
      exact Quotient.inductionOn y (fun x => (e x).mpr (a x))

end Generic

/-- Simultaneous satisfaction and actual ground filter, below a specified
positive condition. No transitivity or external rank hypothesis. -/
theorem product_truth [Countable M.obj] (laws : M.ZFC) {k j x b ν p : M.obj}
    (fair : FairProduct M k j x b ν) (hp : Positive M b ν p) :
    let R := randomOrder laws fair.2.2.2.1
    ∃ G, p ∈ G ∧ GroundFilter M b ν G ∧ ∃ h : Generic R G,
      ∀ s φ, Formula.holds h.mem (h.name ∘ s) φ ↔ Seen G (Forces R s φ) := by
  obtain ⟨G,h,mem⟩ := generate (randomOrder laws fair.2.2.2.1) hp
  exact ⟨G,mem,random_filter laws _ h,h,h.truth⟩

#print axioms product_truth
end IU11121.Forcing
