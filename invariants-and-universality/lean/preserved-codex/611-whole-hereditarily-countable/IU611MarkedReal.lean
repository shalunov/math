import IU611NaturalAddress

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

def Mark (M : Sets.{u}) (d r i n : M.obj) :=
  (∃ j, M.mem j d ∧ Encode M M.empty j n) ∨
  Encode M M.one i n ∨ ∃ j k l, M.atPair r j k ∧ Encode M j k l ∧ Encode M M.two l n

def Marks (M : Sets.{u}) (d r i x : M.obj) :=
  ∀ n, M.mem n M.omega → (M.atPair x n M.one ↔ Mark M d r i n)

theorem marking (hc : Cantor M c) (d r i : M.obj) : ∃ x, M.mem x c ∧ Marks M d r i x := by
  let P := fun n t => (Mark M d r i n ∧ t = M.one) ∨ (¬ Mark M d r i n ∧ t = M.empty)
  have e (n) (_ : M.mem n M.omega) : ∃ t, M.mem t M.two ∧ P n t := by
    by_cases k : Mark M d r i n
    · exact ⟨_,succMem.mpr (.inr rfl),.inl ⟨k,rfl⟩⟩
    exact ⟨_,succMem.mpr (.inl (succMem.mpr (.inr rfl))),.inr ⟨k,rfl⟩⟩
  have un (n) (_ : M.mem n M.omega) (t u) (_ : M.mem t M.two) (_ : M.mem u M.two)
      (l : P n t) (m : P n u) : t = u := by
    rcases l with ⟨k,rfl⟩|⟨k,rfl⟩ <;> rcases m with ⟨h,rfl⟩|⟨h,rfl⟩
    · rfl
    · exact (h k).elim
    · exact (k h).elim
    rfl
  obtain ⟨y,hy,g⟩ := makeGraph (P:=P)
    (by apply L.D.binary;unfold P Mark;repeat' first | apply L.D.encode | foStep) e un
  refine ⟨y,(hc _).mpr hy,fun n hn => ?_⟩
  rcases g n hn with ⟨k,h⟩|⟨k,h⟩
  · rw [←h];exact iff_of_true (hy.2 _ hn).2 k
  exact iff_of_false (fun z => nonzero _ ((val (graph hy) z).2.trans h)) k

theorem twoNeOne (M : Sets.{u}) [z : ZF M] : M.two ≠ M.one := by
  have k : M.mem M.one M.two := succMem.mpr (.inr rfl)
  exact fun e => irreflexive _ (e ▸ k)

theorem marksDom (m : Marks M d r i x) (n : Marks M e s j x) (sub : M.sub d M.omega) :
    M.sub d e := by
  intro a h
  obtain ⟨k,hk,t⟩ := natAddress z.infinity.1.1 (sub _ h)
  rcases (n _ hk).mp ((m _ hk).mpr (.inl ⟨_,h,t⟩)) with ⟨_,v,u⟩|u|⟨_,_,_,_,_,u⟩
  · exact (u.inj t).2 ▸ v
  · exact False.elim (nonzero _ (u.inj t).1)
  exact False.elim (nonzero _ (u.inj t).1)

theorem marksRoot (m : Marks M d r i x) (n : Marks M e s j x) (hi : M.mem i M.omega) :
    i = j := by
  obtain ⟨k,hk,t⟩ := natAddress (z.infinity.1.2 _ z.infinity.1.1) hi
  rcases (n _ hk).mp ((m _ hk).mpr (.inr (.inl t))) with ⟨_,_,u⟩|u|⟨_,_,_,_,_,u⟩
  · exact False.elim (nonzero _ (t.inj u).1)
  · exact (t.inj u).2
  exact False.elim (twoNeOne M (u.inj t).1)

theorem marksRel (m : Marks M d r i x) (n : Marks M e s j x) (sub : M.sub d M.omega)
    (sq : Square M r d) : M.sub r s := by
  intro a h
  obtain ⟨l,b,hl,hb,rfl⟩ := sq _ h
  obtain ⟨p,hp,k⟩ := natAddress (sub _ hl) (sub _ hb)
  obtain ⟨v,hv,t⟩ := natAddress (z.infinity.1.2 _ (z.infinity.1.2 _ z.infinity.1.1)) hp
  have mark : Mark M d r i v := .inr (.inr ⟨l,b,_,h,k,t⟩)
  rcases (n _ hv).mp ((m _ hv).mpr mark) with ⟨_,_,u⟩|u|⟨_,_,_,w,q,u⟩
  · exact False.elim (nonzero _ (t.inj u).1)
  · exact False.elim (twoNeOne M (t.inj u).1)
  obtain rfl := (t.inj u).2
  obtain ⟨rfl,rfl⟩ := k.inj q
  exact w

end IU611.Fusion
