import IU611MarkedReal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

def Pointed (M : Sets.{u}) (x y : M.obj) :=
  ∃ d r i f, Presentation M d r f ∧ M.mem i d ∧ Marks M d r i x ∧ M.atPair f i y

theorem pointedUnique (h : Pointed M x y) (k : Pointed M x v) : y = v := by
  obtain ⟨d,r,i,f,p,u,m,w⟩ := h
  obtain ⟨e,s,j,g,q,l,n,t⟩ := k
  obtain rfl := subExt (marksDom m n p.1) (marksDom n m q.1)
  obtain rfl := subExt (marksRel m n p.1 p.2.1) (marksRel n m q.1 q.2.1)
  obtain rfl := marksRoot m n (p.1 _ u)
  apply readsUnique (p:=M.ordered (M.ordered d r) i)
  · exact ⟨d,r,i,_,f,rfl,rfl,p,u,w⟩
  exact ⟨d,r,i,_,g,rfl,rfl,q,l,t⟩

theorem pointedOnto (hc : Cantor M c) (tr : M.isTrans t) (sm : M.AtMost t M.omega)
    (hy : M.mem y t) : ∃ x, M.mem x c ∧ Pointed M x y := by
  obtain ⟨d,r,f,p,m,o⟩ := L.present tr sm
  obtain ⟨i,hi,rfl⟩ := o _ hy
  obtain ⟨x,hx,l⟩ := marking hc d r i
  exact ⟨x,hx,_,_,_,_,p,hi,l,(m.2 _ hi).2⟩

def Select (M : Sets.{u}) (t x y : M.obj) :=
  (Pointed M x y ∧ M.mem y t) ∨ (y = M.empty ∧ ¬ ∃ u, Pointed M x u ∧ M.mem u t)

theorem selectUnique (h : Select M t x y) (k : Select M t x v) : y = v := by
  rcases h with ⟨p,u⟩|⟨e,n⟩ <;> rcases k with ⟨q,w⟩|⟨l,g⟩
  · exact pointedUnique p q
  · exact False.elim (g ⟨_,p,u⟩)
  · exact False.elim (n ⟨_,q,w⟩)
  exact e.trans l.symm

theorem transEmpty (tr : M.isTrans t) (ne : t ≠ M.empty) : M.mem M.empty t := by
  obtain ⟨a,ha,v⟩ := z.foundation _ ne
  have e : a = M.empty := z.ext _ _ fun i => iff_of_false
    (fun h => v _ h (tr _ ha _ h)) (z.empty_spec _)
  exact e ▸ ha

theorem realOnto (hc : Cantor M c) (tr : M.isTrans t) (sm : M.AtMost t M.omega)
    (ne : t ≠ M.empty) : ∃ p, M.Map p c t ∧ M.Onto p c t ∧
      ∀ x, M.mem x c → Select M t x (M.app p x) := by
  have d : DefRel M (Select M t) := by
    apply L.D.binary;unfold Select Pointed Marks Mark
    repeat' first | apply L.D.pres | apply L.D.encode | foStep
  have l (x) (_ : M.mem x c) : ∃ y, M.mem y t ∧ Select M t x y := by
    by_cases h : ∃ y, Pointed M x y ∧ M.mem y t
    · obtain ⟨_,p,k⟩ := h
      exact ⟨_,k,.inl ⟨p,k⟩⟩
    exact ⟨_,transEmpty tr ne,.inr ⟨rfl,h⟩⟩
  obtain ⟨p,m,v⟩ := makeGraph d l (fun _ _ _ _ _ _ => selectUnique)
  refine ⟨_,m,?_,v⟩
  intro y hy
  obtain ⟨x,hx,k⟩ := pointedOnto hc tr sm hy
  exact ⟨x,hx,selectUnique (v _ hx) (.inl ⟨k,hy⟩)⟩

end IU611.Fusion
