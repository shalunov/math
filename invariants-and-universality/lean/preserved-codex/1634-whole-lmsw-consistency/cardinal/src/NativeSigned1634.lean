import NativeWordBound1634

/-! Small internal certificates of incompatibility are stable under
products. All projections and all support bounds are ground operations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

open IU16410.Construct (join join_iff join_bound)
noncomputable section
variable {V : ZFCModel.{0}} {P Q : Poset V} {X Y k K H : V.obj}

def Internal2 (V : ZFCModel.{0}) (L : V.obj → V.obj → Prop) :=
  ∀ {Z : Type} {C : V.Ctx Z} {f g : Z → V.obj}, DF C f → DF C g →
    DP C (fun z => L (f z) (g z))

def Narrow (V : ZFCModel.{0}) (k : V.obj) (L : V.obj → Prop) :=
  ∃ S, V.AtMost S k ∧ ∀ x, L x → V.mem x S

structure Signed (P : Poset V) (X k : V.obj) (L N : V.obj → V.obj → Prop) : Prop where
  pos : Internal2 V L
  neg : Internal2 V N
  small : ∀ p, P.valid p → Narrow V k (L p) ∧ Narrow V k (N p)
  separate : ∀ p, P.valid p → ∀ x, L p x → ¬ N p x
  oppose : ∀ p q, P.valid p → P.valid q → ¬Compatible P p q →
    ∃ x, V.mem x X ∧ L p x ∧ N q x

def SignedOrder (P : Poset V) (k : V.obj) :=
  ∃ X L N, Signed P X k L N

theorem signed_chain (h : SignedOrder P k) (ik : V.InfiniteCard k) (n : V.Next k K)
    (m : V.Next K H) (p : V.Equinum (V.power k) K) (q : V.Equinum (V.power K) H) :
    Chain P K := by
  obtain ⟨X,L,N,s⟩ := h
  intro A b
  obtain ⟨l,t⟩ := V.defineRel A X L (s.pos (DF.here _).up (DF.here _))
  obtain ⟨r,u⟩ := V.defineRel A X N (s.neg (DF.here _).up (DF.here _))
  have bound (F : V.obj → V.obj → Prop) (R : V.obj) (d : V.Rel A X R F)
      (size : ∀ i, P.valid i → Narrow V k (F i)) : Width V X A R k := by
    intro i hi
    obtain ⟨S,hS,g⟩ := size _ (b.1 _ hi)
    obtain ⟨T,j⟩ := V.defineSet X (fun x => V.atPair R i x) (by slots1634)
    refine ⟨T,j,IU16410.ZFCModel.trans (sub_bound ?_) hS⟩
    intro x hx
    obtain ⟨m,e⟩ := (j _).mp hx
    exact g _ ((d.2 _ _ hi m).mp e)
  apply word_bound ik n m p q (X:=X) (L:=l) (N:=r)
  refine ⟨bound _ _ t (fun _ i => (s.small _ i).1),bound _ _ u (fun _ i => (s.small _ i).2),?_,?_⟩
  · exact fun _ i _ j e f => s.separate _ (b.1 _ i) _ ((t.2 _ _ i j).mp e) ((u.2 _ _ i j).mp f)
  · intro i j hi hj ne
    obtain ⟨x,hx,e,f⟩ := s.oppose _ _ (b.1 _ hi) (b.1 _ hj) fun k => ne (b.2 i j hi hj k)
    exact ⟨x,hx,(t.2 _ _ hi hx).mpr e,(u.2 _ _ hj hx).mpr f⟩

theorem bit_bound (ik : V.InfiniteCard k) : V.AtMost V.two k := by
  have i := V.laws.infinity.1
  exact IU16410.ZFCModel.trans (sub_bound (V.omega_ord.1 V.two (i.2 _ (i.2 _ i.1))))
    (sub_bound (inf_sub ik))

theorem two_tags (V : ZFCModel.{0}) : V.mem V.empty V.two ∧ V.mem V.one V.two ∧ V.empty ≠ V.one := by
  have i : V.mem V.empty V.one := (V.mem_succ _ _).mpr (.inr rfl)
  exact ⟨(V.mem_succ _ _).mpr (.inl i),(V.mem_succ _ _).mpr (.inr rfl),
    fun e => IU16410.not_self V _ (e ▸ i : V.mem V.one V.one)⟩

def bothSigns (V : ZFCModel.{0}) (L N : V.obj → V.obj → Prop) (p x : V.obj) :=
  (x = V.ordered V.empty (π₁ V x) ∧ L (π₀ V p) (π₁ V x)) ∨
  (x = V.ordered V.one (π₁ V x) ∧ N (π₁ V p) (π₁ V x))

theorem bothDP {L N : V.obj → V.obj → Prop} (a : Internal2 V L) (b : Internal2 V N) :
    Internal2 V (bothSigns V L N) := by
  intro Z C f g i j
  exact ((DP.eq j ((DF.const _ V.empty).ordered (fieldDF V true j))).both
    (a (fieldDF V false i) (fieldDF V true j))).either
      ((DP.eq j ((DF.const _ V.one).ordered (fieldDF V true j))).both
        (b (fieldDF V true i) (fieldDF V true j)))

theorem both_narrow {L N : V.obj → V.obj → Prop} {p q : V.obj} (ik : V.InfiniteCard k)
    (a : Narrow V k (L p)) (b : Narrow V k (N q)) :
    Narrow V k (bothSigns V L N (V.ordered p q)) := by
  obtain ⟨S,s,u⟩ := a
  obtain ⟨T,t,v⟩ := b
  obtain ⟨W,w⟩ := V.cartesian V.two (join V S T)
  refine ⟨W,product_low w ik (bit_bound ik) (join_bound ik s t),?_⟩
  intro x h
  simp only [bothSigns,π₀_pair,π₁_pair] at h
  rcases h with ⟨e,l⟩|⟨e,l⟩
  · exact (w _).mpr ⟨_,_,(two_tags V).1,(join_iff _ _ _ _).mpr (.inl (u _ l)),by assumption⟩
  · exact (w _).mpr ⟨_,_,(two_tags V).2.1,(join_iff _ _ _ _).mpr (.inr (v _ l)),by assumption⟩

end
end IU1634.Native
