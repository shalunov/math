import IU892SharpMarkov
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

def Overwrite (g f x v T H : X) :=
  MapTo g T H ∧ Get g x v ∧ ∀ y, y ≠ x → SameAt f g y

theorem overwriteD {α : Type*} (g f x v T H : α) :
    D fun e : α → X => Overwrite (e g) (e f) (e x) (e v) (e T) (e H) := by
  unfold Overwrite
  apply D.conj; apply D.MapTo; apply D.conj; apply D.Get
  apply D.all; apply D.imp; apply D.neg; apply D.eq; apply D.SameAt

theorem overwrite (Z : ZF X) (hf : MapTo f T H) (xt : x ∈ₘ T) (vh : v ∈ₘ H) :
    ∃! g, Overwrite g f x v T H := by
  obtain ⟨g,hg,m⟩ := Z.makeMap T H (fun e =>
    (e fstV = e (par x) ∧ e sndV = e (par v)) ∨
    (e fstV ≠ e (par x) ∧ Get (e (par f)) (e fstV) (e sndV)))
    (by apply D.disj; apply D.conj; apply D.eq; apply D.eq; apply D.conj; apply D.neg; apply D.eq
        apply D.Get)
    (by intro i h
        by_cases t : i = x
        · exact ⟨v,⟨vh,.inl ⟨t,rfl⟩⟩,fun _ q => (q.2.resolve_right (fun e => e.1 t)).2⟩
        obtain ⟨y,p⟩ := hf.total h
        exact ⟨y,⟨hf.range p,.inr ⟨t,p⟩⟩,fun _ q =>
          hf.single (q.2.resolve_left (fun e => t e.1)).2 p⟩)
  change ∀ i y, Get g i y → (i = x ∧ y = v) ∨ (i ≠ x ∧ Get f i y) at m
  obtain ⟨r,t⟩ := hg.total xt
  have gr : Get g x v := (m x r t).resolve_right (fun e => e.1 rfl) |>.2 ▸ t
  have other {i b} (u : i ≠ x) (q : Get g i b) : Get f i b :=
    ((m i b q).resolve_left fun e => u e.1).2
  refine ⟨g,⟨hg,gr,fun _ u _ _ p q => hf.single p (other u q)⟩,?_⟩
  rintro g' ⟨h,o,l⟩
  refine Z.mapExt h.1 hg.1 ?_
  intro i _ a b u w
  by_cases eq : i = x
  · subst i
    exact (h.single u o).trans (hg.single gr w)
  exact (l i eq _ _ (other eq w) u).symm

theorem recover (Z : ZF X) (p : MapTo f T H) (q : MapTo g T H)
    (k : Get f x z) (l : Get g x z) {r : X}
    (a : Overwrite r f x i T H) (b : Overwrite r g x j T H) : f = g := by
  refine Z.mapExt p.1 q.1 ?_
  intro y t u v m n
  by_cases e : y = x
  · subst y; exact (p.single m k).trans (q.single l n)
  obtain ⟨s,o⟩ := a.1.total t
  exact (a.2.2 y e _ _ m o).trans (b.2.2 y e _ _ n o).symm

theorem single_slot (Z : ZF X) (hF : PowerOf F T H)
    (hf : MapTo f a F) (inj : InjectiveOn f)
    (mark : ∀ i p, Get f i p → Get p x z) (xt : x ∈ₘ T)
    (hP : ProductOf U a H) : Emb U F := by
  obtain ⟨g,hg,u⟩ := Z.makeMap U F (fun e => ∃ i v p, OP (e fstV) i v ∧ Get (e (par f)) i p ∧
    Overwrite (e sndV) p (e (par x)) v (e (par T)) (e (par H)))
    (by apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply D.OP; apply D.conj; apply D.Get
        apply overwriteD)
    (by intro j h
        obtain ⟨i,v,ia,vh,o⟩ := (hP _).mp h
        obtain ⟨p,t⟩ := hf.total ia
        obtain ⟨m,k,l⟩ := overwrite Z ((hF _).mp (hf.range t)) xt vh
        refine ⟨m,⟨(hF _).mpr k.1,i,v,p,o,t,k⟩,?_⟩
        rintro m' ⟨_,i',v',p',o',t',k'⟩
        obtain ⟨rfl,rfl⟩ := o'.inj o
        obtain rfl := hf.single t' t
        exact l _ k')
  change ∀ j r, Get g j r → ∃ i v p, OP j i v ∧ Get f i p ∧ Overwrite r p x v T H at u
  refine ⟨g,hg,?_⟩
  intro j k r y t
  obtain ⟨i,v,p,o,l,h⟩ := u _ _ y
  obtain ⟨i',v',p',o',l',h'⟩ := u _ _ t
  obtain rfl := h.1.single h.2.1 h'.2.1
  obtain rfl := recover Z ((hF _).mp (hf.range l)) ((hF _).mp (hf.range l'))
    (mark _ _ l) (mark _ _ l') h h'
  obtain rfl := inj _ _ _ l l'
  exact Z.uniqOp o o'

#print axioms single_slot
end IU892Transfer
