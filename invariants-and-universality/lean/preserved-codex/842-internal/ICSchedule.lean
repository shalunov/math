import ICIteration
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

def ticket (z w s i d : V) :=
  ∃ k t, numPair z w i d k ∧ numPair z w t k s
def slot (z w s i d : V) :=
  ticket z w s i d ∨ (¬ ∃ a b, ticket z w s a b) ∧ i = z ∧ d = z
def paymentAt (z w C f s m : V) :=
  ∃ i d j M, slot z w s i d ∧ succ d j ∧ G f i M ∧ lawPortion z w C j M m
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem slotUnique (a : slot z w s i d) (b : slot z w s j k) : i = j ∧ d = k := by
  rcases a with a|⟨no,rfl,rfl⟩
  · rcases b with b|⟨no,_⟩
    · obtain ⟨u,t,l,lt⟩ := a
      obtain ⟨v,r,p,pr⟩ := b
      rw [(h.numPairUnique pr lt).2] at p
      exact h.numPairUnique l p
    · exact (no ⟨_,_,a⟩).elim
  · rcases b with b|⟨_,rfl,rfl⟩
    · exact (no ⟨_,_,b⟩).elim
    · exact ⟨rfl,rfl⟩

theorem slotExists (s : V) : ∃ i d, N w i ∧ N w d ∧ slot z w s i d := by
  by_cases t : ∃ a b, ticket z w s a b
  · obtain ⟨i,d,u,r,l,p⟩ := t
    exact ⟨i,d,l.1,l.2.1,.inl ⟨u,r,l,p⟩⟩
  · exact ⟨z,z,h.zero,h.zero,.inr ⟨t,rfl,rfl⟩⟩

theorem laterSlot (ni : N w i) (nd : N w d) (nt : N w t) :
    ∃ s, N w s ∧ sub t s ∧ slot z w s i d := by
  obtain ⟨k,p,_⟩ := h.numPairExists ni nd
  obtain ⟨s,r,_⟩ := h.numPairExists nt (numPairNat p)
  refine ⟨s,numPairNat r,?_,.inl ⟨k,t,p,r⟩⟩
  let u : NN h := ⟨t,nt⟩
  let v : NN h := ⟨k,numPairNat p⟩
  rw [(NN.pairSpec u v).mp r]
  exact show u ≤ (u+v)*(u+v)+u from le_add_of_nonneg_left (NN.nonneg _)

theorem payIff (ff : fn f (N w) (law z w (allY C))) (sl : slot z w s i d)
    (im : G f i M) (dj : succ d j) : paymentAt z w C f s m ↔ lawPortion z w C j M m := by
  refine ⟨?_,fun t => ⟨i,d,j,M,sl,dj,im,t⟩⟩
  rintro ⟨i',d',j',M',sl',dj',im',p⟩
  obtain ⟨u,v⟩ := h.slotUnique sl' sl
  subst i'; subst d'
  rwa [h.uniqueSucc dj' dj,ff.unique im' im (ff.typed im).1] at p

theorem schedule (ff : fn f (N w) (law z w (allY C))) :
    ∃ g, fn g (N w) (law z w (allY C)) ∧ ∀ i M, G f i M → ∀ d : NN h,
      ∀ t, N w t → ∃ s m, sub t s ∧ G g s m ∧ lawPortion z w C d.next.val M m := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨g,fg,pg⟩ := h.assign w (paymentAt z w C f) (by fm) (law z w (allY C)) (by
    intro s _
    obtain ⟨i,d,ni,nd,sl⟩ := h.slotExists s
    obtain ⟨M,im⟩ := ff.val ni
    let a : NN h := ⟨d,nd⟩
    have pos : 0 < a.next := lt_of_le_of_lt a.nonneg a.nextGt
    obtain ⟨m,p,u⟩ := h.lawPortionExists (ff.typed im).2 pos
    exact ⟨m,(h.payIff ff sl im a.step).mpr p,fun _ v => u _ ((h.payIff ff sl im a.step).mp v)⟩)
    (fun _ _ _ ⟨_,_,_,_,_,_,_,v⟩ => v.1)
  refine ⟨g,fg,?_⟩
  intro i M im d t nt
  obtain ⟨s,ns,ts,sl⟩ := h.laterSlot (ff.typed im).1 d.nat nt
  obtain ⟨m,sm⟩ := fg.val ns
  exact ⟨s,m,ts,sm,(h.payIff ff sl im d.step).mp ((pg _ _).mp sm).2⟩
end ZF
end
end IU842
