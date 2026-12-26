import IU884InternalColumns

/-!
# Internal §8.8.4. Oracle-machine translation and event comparison

The machine construction compiles arbitrary internal programs and
simulates full halting traces in the membership structure. The Walsh
calculation uses internal sets of signed summands and bijections of
cancelling terms. No internal natural number is assumed standard.
The endpoint is ColumnComparison, a component of Whole.
-/

/-! ## Trace -/

namespace InvariantsUniversality.Internal884.Machine
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {p q n m l a b d t f g r s i j k u v w x y z X Y c : M}

/-- Graph extension by one final configuration. -/
theorem snoc {P : M → Prop} (h : Graph f n P) (v : P x) :
    ∃ g, Graph g (succ n) P ∧ edge g n x ∧ Sub f g := by
  let g := insertM (op n x) f
  have e (i y : M) : edge g i y ↔ edge f i y ∨ i = n ∧ y = x := by
    rw [edge_iff,add_spec,edge_iff]
    exact or_congr Iff.rfl ⟨op_inj,by rintro ⟨rfl,rfl⟩;rfl⟩
  have a (i : M) (l : i ∈ₘ n) : i ∈ₘ succ n := (mem_succ _ _).mpr (.inl l)
  refine ⟨g,⟨?_,?_,?_⟩,(e _ _).mpr (.inr ⟨rfl,rfl⟩),
    fun _ u => (add_spec _ _ _).mpr (.inl u)⟩
  · intro z u
    rcases (add_spec _ _ _).mp u with l|rfl
    · obtain ⟨i,y,b,c,k⟩ := h.1 _ l
      exact ⟨_,_,a _ b,c,k⟩
    · exact ⟨_,_,successor_mem _,v,op_spec.mpr rfl⟩
  · intro i k
    rcases (mem_succ _ _).mp k with l|rfl
    · obtain ⟨_,c⟩ := h.2.1 _ l
      exact ⟨_,(e _ _).mpr (.inl c)⟩
    · exact ⟨_,(e _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  · intro i y z u w
    rcases (e _ _).mp u with b|⟨rfl,rfl⟩ <;> rcases (e _ _).mp w with c|⟨l,rfl⟩
    · exact h.2.2 _ _ _ b c
    · subst i
      exact (mem_irrefl _ (Graph.typed h b).1).elim
    · exact (mem_irrefl _ (Graph.typed h c).1).elim
    · rfl

theorem larger (h : Sub f g) (t : edge f i x) : edge g i x :=
  edge_iff.mpr (h _ (edge_iff.mp t))

theorem graph_same {P : M → Prop} (u : Graph f n P) (v : Graph g n P)
    (d : ∀ i x, edge f i x → edge g i x) : f = g := by
  apply ZF.ext
  intro p
  constructor
  · intro a
    obtain ⟨i,x,_,_,b⟩ := u.1 _ a
    rw [op_spec.mp b]
    exact edge_iff.mp (d i x ⟨_,a,b⟩)
  · intro a
    obtain ⟨i,x,hi,_,b⟩ := v.1 _ a
    obtain ⟨y,t⟩ := u.2.1 _ hi
    obtain rfl := v.2.2 i x y ⟨_,a,b⟩ (d _ _ t)
    rw [op_spec.mp b]
    exact edge_iff.mp t

abbrev Regs (r : M) := MapOn r ωₘ ωₘ
def Init (i r : M) := edge r ∅ₘ i ∧ ∀ j, j ∈ₘ ωₘ → ¬ j = ∅ₘ → edge r j ∅ₘ
def Trace (p X i f k : M) :=
  k ∈ₘ ωₘ ∧ (∃ j, IsSucc k j ∧ Graph f j Config) ∧
  (∃ c r, edge f ∅ₘ c ∧ IsOP ∅ₘ r c ∧ Init i r) ∧
  ∀ m n c d, m ∈ₘ k → IsSucc m n → edge f m c → edge f n d → Step p X c d
def At (p X i a r : M) :=
  ∃ f k c, Trace p X i f k ∧ edge f k c ∧ IsOP a r c

theorem Trace.graph (h : Trace p X i f k) : Graph f (succ k) Config := by
  obtain ⟨j,hj,t⟩ := h.2.1
  rwa [succ_eq hj] at t

theorem Trace.extends (h : Trace p X i f k) (a : edge f k c)
    (v : Config d) (s : Step p X c d) :
    ∃ g, Trace p X i g (succ k) ∧ edge g (succ k) d := by
  obtain ⟨g,w,e,t⟩ := snoc h.graph v
  obtain ⟨u,r,k',x,y⟩ := h.2.2.1
  refine ⟨_,⟨next_nat h.1,⟨_,mem_succ _,w⟩,⟨_,_,larger t k',x,y⟩,?_⟩,e⟩
  intro l m b z b' j q p'
  obtain ⟨l',o⟩ := h.graph.2.1 _ b'
  obtain rfl := w.2.2 _ _ _ q (larger t o)
  rcases (mem_succ _ _).mp b' with u|rfl
  · have hm : m ∈ₘ succ k := by
      rw [succ_eq j]
      exact (mem_succ _ _).mpr (succ_before l k h.1 u)
    obtain ⟨m',u'⟩ := h.graph.2.1 _ hm
    obtain rfl := w.2.2 _ _ _ p' (larger t u')
    exact h.2.2.2 _ _ _ _ u j o u'
  · rw [succ_eq j] at p'
    rwa [w.2.2 _ _ _ q (larger t a),w.2.2 _ _ _ p' e]

theorem At.start (h : Regs r) (v : Init i r) : At p X i ∅ₘ r := by
  have empty : Graph (∅ₘ : M) ∅ₘ Config :=
    ⟨fun _ k => (zero _ k).elim,fun _ k => (zero _ k).elim,
      fun _ _ _ k => (zero _ (edge_iff.mp k)).elim⟩
  have b : Config (op ∅ₘ r) := ⟨_,_,zero_nat,h,op_spec.mpr rfl⟩
  obtain ⟨f,g,e,_⟩ := snoc empty b
  exact ⟨_,_,_,⟨zero_nat,⟨_,mem_succ _,g⟩,⟨_,_,e,op_spec.mpr rfl,v⟩,
    fun _ _ _ _ k => (zero _ k).elim⟩,e,op_spec.mpr rfl⟩

theorem At.info (h : At p X i a r) : a ∈ₘ ωₘ ∧ Regs r := by
  obtain ⟨_,_,_,t,e,k⟩ := h
  obtain ⟨_,_,u,v,l⟩ := (Graph.typed t.graph e).2
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp k).symm.trans (op_spec.mp l))
  exact ⟨u,v⟩

theorem At.step (h : At p X i a r) (hb : b ∈ₘ ωₘ) (hs : Regs s)
    (l : Step p X (op a r) (op b s)) : At p X i b s := by
  obtain ⟨_,_,_,t,e,c⟩ := h
  rw [op_spec.mp c] at e
  obtain ⟨_,q,k⟩ := t.extends e ⟨_,_,hb,hs,op_spec.mpr rfl⟩ l
  exact ⟨_,_,_,q,k,op_spec.mpr rfl⟩

theorem At.finish (h : At p X i a r) (z : CodeAt p a b j y n) : Runs p X i b := by
  obtain ⟨_,_,_,t,e,c⟩ := h
  exact ⟨_,_,_,t.1,mem_succ _,t.graph,t.2.2.1,t.2.2.2,_,_,_,_,_,_,e,c,z⟩

end
end InvariantsUniversality.Internal884.Machine

/-! ## State -/

namespace InvariantsUniversality.Internal884.Machine
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {p q n m l a b d t f g r s i j k u v w x y z X Y c : M}


theorem register_set (h : Regs r) (hi : i ∈ₘ ωₘ) (hv : v ∈ₘ ωₘ) :
    ∃ s, Regs s ∧ Change r s i v := by
  let P := fun a b => (a = i ∧ b = v) ∨ (¬ a = i ∧ edge r a b)
  have t (a : M) (ha : a ∈ₘ ωₘ) : ∃ b, b ∈ₘ ωₘ ∧ P a b := by
    by_cases e : a = i
    · exact ⟨_,hv,.inl ⟨e,rfl⟩⟩
    · obtain ⟨b,w⟩ := h.2.1 _ ha
      exact ⟨_,(h.val w).2,.inr ⟨e,w⟩⟩
  have u (a : M) (_ : a ∈ₘ ωₘ) (b c : M) (e : P a b) (d : P a c) : b = c := by
    rcases e with ⟨l,rfl⟩|⟨l,k⟩ <;> rcases d with ⟨m,rfl⟩|⟨m,q⟩
    · rfl
    · exact (m l).elim
    · exact (l m).elim
    · exact h.2.2 _ _ _ k q
  obtain ⟨s,hs,d⟩ := graph_of P (by iu884_formula) t u
  exact ⟨_,hs,(d _ _).mpr ⟨hi,.inl ⟨rfl,rfl⟩⟩,
    fun _ _ e l => (d _ _).mpr ⟨(h.val l).1,.inr ⟨e,l⟩⟩⟩

omit [ZF M] in
theorem changed (h : Change r s i u) (l : Change s t i v) : Change r t i v :=
  ⟨l.1,fun _ _ e k => l.2 _ _ e (h.2 _ _ e k)⟩

omit [ZF M] in
theorem id_change (u : edge r i v) : Change r r i v := ⟨u,fun _ _ _ l => l⟩

theorem change_eq (h : Regs r) (k : Regs s) (t : edge r i v) (u : Change r s i v) :
    r = s := by
  apply graph_same h k
  intro j x e
  by_cases a : j = i
  · subst j
    rw [h.2.2 _ _ _ e t]
    exact u.1
  · exact u.2 _ _ a e

def PairState (r s i j x y : M) :=
  edge s i x ∧ edge s j y ∧ ∀ a b, ¬a = i → ¬a = j → edge r a b → edge s a b

omit [ZF M] in
theorem pair_id (a : edge r i x) (b : edge r j y) : PairState r r i j x y :=
  ⟨a,b,fun _ _ _ _ k => k⟩

omit [ZF M] in
theorem PairState.left (p : PairState r s i j x y) (e : i ≠ j) (c : Change s t i v) :
    PairState r t i j v y :=
  ⟨c.1,c.2 _ _ e.symm p.2.1,fun _ _ a b k => c.2 _ _ a (p.2.2 _ _ a b k)⟩

omit [ZF M] in
theorem PairState.right (p : PairState r s i j x y) (e : i ≠ j) (c : Change s t j v) :
    PairState r t i j x v :=
  ⟨c.2 _ _ e p.1,c.1,fun _ _ a b k => c.2 _ _ b (p.2.2 _ _ a b k)⟩

theorem PairState.close (p : PairState r s i j x y) (h : Regs r) (v : edge r j y) :
    Change r s i x := by
  refine ⟨p.1,?_⟩
  intro a b u l
  by_cases e : a = j
  · subst a
    rw [h.2.2 _ _ _ l v]
    exact p.2.1
  · exact p.2.2 _ _ u e l

theorem At.inc (h : At p X u a r) (l : CodeAt p a (num 2) i b c)
    (hb : b ∈ₘ ωₘ) (v : edge r i x) :
    ∃ s, At p X u b s ∧ Change r s i (succ x) := by
  obtain ⟨s,k,d⟩ := register_set h.info.2 (h.info.2.val v).1 (next_nat (h.info.2.val v).2)
  exact ⟨s,h.step hb k ⟨_,_,_,_,_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,l,v,
    .inl ⟨rfl,rfl,_,mem_succ _,d⟩⟩,d⟩

theorem At.dec (h : At p X u a r) (l : CodeAt p a (num 3) i b c)
    (hb : b ∈ₘ ωₘ) (v : edge r i (succ x)) :
    ∃ s, At p X u b s ∧ Change r s i x := by
  have t := h.info.2.val v
  obtain ⟨s,k,d⟩ := register_set h.info.2 t.1 (nat_sub _ t.2 _ (successor_mem _))
  exact ⟨s,h.step hb k ⟨_,_,_,_,_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,l,v,
    .inr (.inl ⟨rfl,.inr ⟨rfl,_,mem_succ _,d⟩⟩)⟩,d⟩

theorem At.zero (h : At p X u a r) (l : CodeAt p a (num 3) i b c)
    (hc : c ∈ₘ ωₘ) (v : edge r i ∅ₘ) : At p X u c r :=
  h.step hc h.info.2 ⟨_,_,_,_,_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,l,v,
    .inr (.inl ⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩

theorem At.ask (h : At p X u a r) (l : CodeAt p a (num 4) i b c)
    (hd : d ∈ₘ ωₘ) (v : edge r i x)
    (k : (x ∈ₘ X ∧ d = b) ∨ (¬x ∈ₘ X ∧ d = c)) : At p X u d r :=
  h.step hd h.info.2 ⟨_,_,_,_,_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,l,v,
    .inr (.inr ⟨rfl,rfl,k⟩)⟩
end
end InvariantsUniversality.Internal884.Machine

/-! ## Build -/

namespace InvariantsUniversality.Internal884.Machine
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {p q n m l a b d t f g r s i j k u v w x y z X Y c : M}

/-- A partial program with an internal bound on its occupied labels. -/
def Ready (p n : M) := n ∈ₘ ωₘ ∧ Functional p ∧
  ∀ z, z ∈ₘ p → ∃ j i, j ∈ₘ n ∧ Instruction i ∧ IsOP j i z
def Hole (p a : M) := ∀ x, ¬ edge p a x
def Patch (p n a q m : M) := Ready q m ∧ Sub n m ∧ Sub p q ∧
  ∀ b, b ∈ₘ n → ¬b = a → Hole p b → Hole q b
def Build (a : M) (S : M → Prop) :=
  ∀ p n, Ready p n → a ∈ₘ n → Hole p a →
    ∃ q m, Patch p n a q m ∧ ∀ P, Sub q P → S P

theorem Ready.empty (hn : n ∈ₘ ωₘ) : Ready ∅ₘ n :=
  ⟨hn,fun _ _ _ h => (zero _ (edge_iff.mp h)).elim,fun _ h => (zero _ h).elim⟩

theorem Ready.valid (h : Ready p n) (e : edge p a i) : a ∈ₘ n ∧ Instruction i := by
  obtain ⟨_,_,k,l,t⟩ := h.2.2 _ (edge_iff.mp e)
  obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp t)
  exact ⟨k,l⟩

theorem Ready.reserve (h : Ready p n) : Ready p (succ n) := by
  refine ⟨next_nat h.1,h.2.1,?_⟩
  intro x hx
  obtain ⟨i,v,l,k,t⟩ := h.2.2 _ hx
  exact ⟨_,_,(mem_succ _ _).mpr (.inl l),k,t⟩

theorem Ready.free (h : Ready p n) : Hole p n :=
  fun _ k => mem_irrefl _ (h.valid k).1

theorem code (ht : t ∈ₘ num 5) (hi : i ∈ₘ ωₘ) (hy : y ∈ₘ ωₘ) (hz : z ∈ₘ ωₘ) (a : M) :
    Build a (fun P => CodeAt P a t i y z) := by
  intro p n hp ha h
  let v := Inst t i y z
  let q := insertM (op a v) p
  have e (b w : M) : edge q b w ↔ edge p b w ∨ b = a ∧ w = v := by
    rw [edge_iff,add_spec,edge_iff]
    exact or_congr Iff.rfl ⟨op_inj,by rintro ⟨rfl,rfl⟩;rfl⟩
  refine ⟨q,n,⟨⟨hp.1,?_,?_⟩,sub_self _,fun _ l => (add_spec _ _ _).mpr (.inl l),?_⟩,?_⟩
  · intro j b c l u
    rcases (e _ _).mp l with k|⟨rfl,rfl⟩ <;> rcases (e _ _).mp u with w|⟨d,rfl⟩
    · exact hp.2.1 _ _ _ k w
    · exact (h _ (d ▸ k)).elim
    · exact (h _ w).elim
    · rfl
  · intro b l
    rcases (add_spec _ _ _).mp l with w|rfl
    · exact hp.2.2 _ w
    · exact ⟨_,v,ha,⟨_,_,_,_,_,_,ht,hi,hy,hz,op_spec.mpr rfl,op_spec.mpr rfl,
        op_spec.mpr rfl⟩,op_spec.mpr rfl⟩
  · intro b _ d l w j
    exact ((e _ _).mp j).elim (l _) (fun z => d z.1)
  · intro P t'
    exact ⟨v,_,_,larger t' ((e _ _).mpr (.inr ⟨rfl,rfl⟩)),op_spec.mpr rfl,
      op_spec.mpr rfl,op_spec.mpr rfl⟩

theorem Build.map {S T : M → Prop} (u : Build a S) (f : ∀ P, S P → T P) : Build a T := by
  intro p n h l k
  obtain ⟨q,m,c,r⟩ := u _ _ h l k
  exact ⟨_,_,c,fun P w => f _ (r P w)⟩

/-- Link at a new label. Arbitrary jumps backwards to an earlier
entry are allowed and are used for data-dependent loops. -/
theorem link {S : M → Prop} {L R : M → M → Prop}
    (u : ∀ b, b ∈ₘ ωₘ → Build a (L b)) (v : ∀ b, b ∈ₘ ωₘ → Build b (R b))
    (f : ∀ b, b ∈ₘ ωₘ → ∀ P, L b P → R b P → S P) : Build a S := by
  intro p n h l k
  obtain ⟨q,m,c,r⟩ := u n h.1 p (succ n) h.reserve ((mem_succ _ _).mpr (.inl l)) k
  have ne : n ≠ a := fun e => mem_irrefl n (e.symm ▸ l)
  obtain ⟨g,j,d,s⟩ := v n h.1 q m c.1 (c.2.1 _ (successor_mem _))
    (c.2.2.2 _ (successor_mem _) ne h.free)
  have nm : Sub n m := fun _ e => c.2.1 _ ((mem_succ _ _).mpr (.inl e))
  refine ⟨_,_,⟨d.1,sub_trans nm d.2.1,sub_trans c.2.2.1 d.2.2.1,?_⟩,
    fun P t => f _ h.1 P (r _ (sub_trans d.2.2.1 t)) (s _ t)⟩
  intro b hb e w
  exact d.2.2.2 _ (nm _ hb) (fun z => mem_irrefl _ (z ▸ hb))
    (c.2.2.2 _ ((mem_succ _ _).mpr (.inl hb)) e w)

theorem totalize (h : Ready p n) : ∃ P, Program P ∧ Sub p P := by
  let z : M := Inst ∅ₘ ∅ₘ ∅ₘ ∅ₘ
  let P := fun j v => edge p j v ∨ (Hole p j ∧ v = z)
  have hi : Instruction z := ⟨_,_,_,_,_,_,num_lt (by decide : 0 < 5),zero_nat,zero_nat,zero_nat,
    op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩
  have typed (j v : M) (k : P j v) : Instruction v := by
    rcases k with l|⟨_,rfl⟩
    · exact (h.valid l).2
    · exact hi
  have t (j : M) : ∃ v, P j v := by
    by_cases e : ∃ v, edge p j v
    · obtain ⟨_,l⟩ := e
      exact ⟨_,.inl l⟩
    · exact ⟨_,.inr ⟨fun _ k => e ⟨_,k⟩,rfl⟩⟩
  have u (j x y : M) (l : P j x) (k : P j y) : x = y := by
    rcases l with a|⟨a,rfl⟩ <;> rcases k with b|⟨b,rfl⟩
    · exact h.2.1 _ _ _ a b
    · exact (b _ a).elim
    · exact (a _ b).elim
    · rfl
  let W := fun j x => ∃ v, P j v ∧ IsOP j v x
  have ex (j : M) (_ : j ∈ₘ n) : ∃! x, W j x := by
    obtain ⟨v,k⟩ := t j
    refine ⟨_,⟨_,k,op_spec.mpr rfl⟩,?_⟩
    rintro y ⟨w,l,e⟩
    rw [op_spec.mp e,u _ _ _ l k]
  obtain ⟨f,g⟩ := replacement n W (by iu884_formula) ex
  have e (j v : M) : edge f j v ↔ j ∈ₘ n ∧ P j v := by
    rw [edge_iff,g]
    constructor
    · rintro ⟨_,a,_,b,k⟩
      obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp k)
      exact ⟨a,b⟩
    · exact fun a => ⟨_,a.1,_,a.2,op_spec.mpr rfl⟩
  refine ⟨f,⟨_,h.1,?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,k,v,l,b⟩ := (g _).mp hx
    exact ⟨_,_,k,typed _ _ l,b⟩
  · intro j hj
    obtain ⟨_,k⟩ := t j
    exact ⟨_,(e _ _).mpr ⟨hj,k⟩⟩
  · exact fun _ _ _ a b => u _ _ _ ((e _ _).mp a).2 ((e _ _).mp b).2
  · intro x hx
    obtain ⟨i,v,k,_,l⟩ := h.2.2 _ hx
    exact (g _).mpr ⟨_,k,_,.inl ⟨_,hx,l⟩,l⟩
end
end InvariantsUniversality.Internal884.Machine

/-! ## Loop -/

namespace InvariantsUniversality.Internal884.Machine
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {p q n m l a b d t f g r s i j k u v w x y z X Y c : M}

set_option maxHeartbeats 4000000

theorem shifted_iter (a0 : Iter x f g) (b0 : Iter y f r) (e : edge f x y)
    (h : MapOn f ωₘ ωₘ) :
    ∀ n, n ∈ₘ ωₘ → ∀ v, edge g (succ n) v → edge r n v := by
  suffices b : ∀ n, n ∈ₘ ωₘ → ∀ j v, IsSucc n j → edge g j v → edge r n v from
    fun _ l _ k => b _ l _ _ (mem_succ _) k
  refine omega_induction (fun n => ∀ j v, IsSucc n j → edge g j v → edge r n v)
    (by iu884_formula) ?_ ?_
  · intro j v q k
    rw [succ_eq q] at k
    rw [a0.1.2.2 _ _ _ k (a0.next zero_nat a0.2.1 e)]
    exact b0.2.1
  intro n hn ih j v q k
  rw [succ_eq q] at k
  obtain ⟨l,u⟩ := a0.1.2.1 _ (next_nat hn)
  obtain ⟨t,w⟩ := h.2.1 _ (a0.1.val u).2
  rw [a0.1.2.2 _ _ _ k (a0.next (next_nat hn) u w)]
  exact b0.next hn (ih _ _ (mem_succ _) u) w

/-- One pass through a loop pops one f-step off the first register
and applies a g-step to the second. The trace is an object of M. -/
def TurnAt (p a i j f g r : M) :=
  ∀ X u s x v y w, At p X u a s → PairState r s i j v y →
    edge f x v → edge g y w → ∃ t, At p X u a t ∧ PairState r t i j x w

/-- This induction is on omega in M, not on an external execution count. -/
theorem loop_run (b : TurnAt p a i j f g r) (hf : MapOn f ωₘ ωₘ) (hg : MapOn g ωₘ ωₘ)
    (l : Iter x f d) (X u : M) :
    ∀ n, n ∈ₘ ωₘ → ∀ s y h z, At p X u a s → PairState r s i j z y →
      edge d n z → Iter y g h → ∀ w, edge h n w →
        ∃ t, At p X u a t ∧ PairState r t i j x w := by
  refine omega_induction (fun n => ∀ s y h z, At p X u a s → PairState r s i j z y →
      edge d n z → Iter y g h → ∀ w, edge h n w →
        ∃ t, At p X u a t ∧ PairState r t i j x w) (by iu884_formula) ?_ ?_
  · intro s y h z t state dz it w hw
    rw [it.1.2.2 _ _ _ hw it.2.1]
    rw [l.1.2.2 _ _ _ dz l.2.1] at state
    exact ⟨_,t,state⟩
  intro n hn ih s y h z t state dz it w hw
  obtain ⟨v,k⟩ := l.1.2.1 _ hn
  obtain ⟨v',k'⟩ := hf.2.1 _ (l.1.val k).2
  obtain rfl := l.1.2.2 _ _ _ dz (l.next hn k k')
  obtain ⟨y',e⟩ := hg.2.1 _ (t.info.2.val state.2.1).2
  obtain ⟨q,tq,sq⟩ := b _ _ _ _ _ _ _ t state k' e
  obtain ⟨h',it'⟩ := iter_exists (hg.val e).2 hg
  exact ih q _ _ _ tq sq k it' _ (shifted_iter it it' e hg n hn _ hw)

def Inc (f : M) := MapOn f ωₘ ωₘ ∧ ∀ i x, edge f i x ↔ i ∈ₘ ωₘ ∧ IsSucc i x
def Inc2 (f : M) := MapOn f ωₘ ωₘ ∧ ∀ i x, edge f i x ↔ i ∈ₘ ωₘ ∧ ∃ y, IsSucc i y ∧ IsSucc y x

theorem inc_exists : ∃ f : M, Inc f :=
  graph_of IsSucc (by iu884_formula)
    (fun _ h => ⟨_,next_nat h,mem_succ _⟩)
    (fun _ _ _ _ p q => (succ_eq p).trans (succ_eq q).symm)

theorem inc2_exists : ∃ f : M, Inc2 f := by
  refine graph_of (fun i x => ∃ y, IsSucc i y ∧ IsSucc y x) (by iu884_formula)
    (fun _ h => ⟨_,next_nat (next_nat h),_,mem_succ _,mem_succ _⟩) ?_
  rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
  rw [succ_eq b,succ_eq d,succ_eq a,succ_eq c]

theorem Inc.iter (h : Inc f) : ∃ g, Iter ∅ₘ f g ∧ ∀ i, i ∈ₘ ωₘ → edge g i i := by
  obtain ⟨g,t⟩ := iter_exists zero_nat h.1
  exact ⟨g,t,omega_induction (fun i => edge g i i) (by iu884_formula) t.2.1
    fun _ hi k => t.next hi k ((h.2 _ _).mpr ⟨hi,mem_succ _⟩)⟩

theorem Inc2.dbl_iter (h : Inc2 f) : Iter ∅ₘ f (dbl M) := by
  refine ⟨twice_graph.1,twice_graph.2.1,?_⟩
  intro i j x y _ b t u
  obtain ⟨_,_,a,c⟩ := (h.2 _ _).mp u
  rw [succ_eq b,succ_eq c,succ_eq a]
  exact twice_graph.2.2 _ _ t

theorem Inc2.push_iter (h : Inc2 f) (b : Bool) :
    ∃ g, Iter (push b (⟨∅ₘ,zero_nat⟩ : Index M)).val f g ∧
      ∀ i : Index M, edge g i.val (push b i).val := by
  obtain ⟨g,t⟩ := push_rep (M:=M) b
  refine ⟨g,⟨t.1,t.2 ⟨∅ₘ,zero_nat⟩,?_⟩,t.2⟩
  intro i j x y hi l k u
  let z : Index M := ⟨i,hi⟩
  let w : Index M := ⟨succ i,next_nat hi⟩
  obtain ⟨_,_,a,c⟩ := (h.2 _ _).mp u
  rw [succ_eq l,succ_eq c,succ_eq a,(t.atEdge z _).mp k,t.atEdge w]
  have v := twice_graph.1.2.2 _ _ _ (low_edge w) (twice_graph.2.2 _ _ (low_edge z))
  cases b
  · exact v.symm
  · exact congrArg succ v.symm
end
end InvariantsUniversality.Internal884.Machine

/-! ## Blocks -/

namespace InvariantsUniversality.Internal884.Machine
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {p q n m l a b d t f g r s i j k u v w x y z X Y c : M}


theorem inc_code (hi : i ∈ₘ ωₘ) (hb : b ∈ₘ ωₘ) (a : M) :
    Build a (fun P => CodeAt P a (num 2) i b b) :=
  code (num_lt (by decide : 2 < 5)) hi hb hb a

theorem dec_code (hi : i ∈ₘ ωₘ) (hb : b ∈ₘ ωₘ) (hc : c ∈ₘ ωₘ) (a : M) :
    Build a (fun P => CodeAt P a (num 3) i b c) :=
  code (num_lt (by decide : 3 < 5)) hi hb hc a

/-- Each line of the following blocks is an actual instruction in P. -/
def Drain (p a b i j : M) :=
  ∃ l, l ∈ₘ ωₘ ∧ CodeAt p a (num 3) i l b ∧ CodeAt p l (num 2) j a a
def Twice (p a b i j : M) :=
  ∃ l k, l ∈ₘ ωₘ ∧ k ∈ₘ ωₘ ∧ CodeAt p a (num 3) i l b ∧
    CodeAt p l (num 2) j k k ∧ CodeAt p k (num 2) j a a
def Split (p a b c i j : M) :=
  ∃ l k, l ∈ₘ ωₘ ∧ k ∈ₘ ωₘ ∧ CodeAt p a (num 3) i l b ∧
    CodeAt p l (num 3) i k c ∧ CodeAt p k (num 2) j a a

theorem drain_code (hi : i ∈ₘ ωₘ) (hj : j ∈ₘ ωₘ) (ha : a ∈ₘ ωₘ) (hb : b ∈ₘ ωₘ) :
    Build a (fun P => Drain P a b i j) :=
  link (L:=fun l P => CodeAt P a (num 3) i l b) (R:=fun l P => CodeAt P l (num 2) j a a)
    (fun _ hl => dec_code hi hl hb _) (fun _ _ => inc_code hj ha _)
    (fun _ hl _ v w => ⟨_,hl,v,w⟩)

theorem twice_code (hi : i ∈ₘ ωₘ) (hj : j ∈ₘ ωₘ) (ha : a ∈ₘ ωₘ) (hb : b ∈ₘ ωₘ) :
    Build a (fun P => Twice P a b i j) := by
  refine link (L:=fun l P => CodeAt P a (num 3) i l b)
    (R:=fun l P => ∃ k, k ∈ₘ ωₘ ∧ CodeAt P l (num 2) j k k ∧ CodeAt P k (num 2) j a a)
    (fun _ hl => dec_code hi hl hb _) ?_ ?_
  · intro l _
    exact link (L:=fun k P => CodeAt P l (num 2) j k k)
      (R:=fun k P => CodeAt P k (num 2) j a a)
      (fun _ hk => inc_code hj hk _) (fun _ _ => inc_code hj ha _)
      (fun _ hk _ u v => ⟨_,hk,u,v⟩)
  · rintro _ hl _ v ⟨_,hk,q,t⟩
    exact ⟨_,_,hl,hk,v,q,t⟩

theorem split_code (hi : i ∈ₘ ωₘ) (hj : j ∈ₘ ωₘ) (ha : a ∈ₘ ωₘ)
    (hb : b ∈ₘ ωₘ) (hc : c ∈ₘ ωₘ) : Build a (fun P => Split P a b c i j) := by
  refine link (L:=fun l P => CodeAt P a (num 3) i l b)
    (R:=fun l P => ∃ k, k ∈ₘ ωₘ ∧ CodeAt P l (num 3) i k c ∧ CodeAt P k (num 2) j a a)
    (fun _ hl => dec_code hi hl hb _) ?_ ?_
  · intro l _
    exact link (L:=fun k P => CodeAt P l (num 3) i k c)
      (R:=fun k P => CodeAt P k (num 2) j a a)
      (fun _ hk => dec_code hi hk hc _) (fun _ _ => inc_code hj ha _)
      (fun _ hk _ u v => ⟨_,hk,u,v⟩)
  · rintro _ hl _ v ⟨_,hk,q,t⟩
    exact ⟨_,_,hl,hk,v,q,t⟩

theorem Drain.turn (h : Drain p a b i j) (e : i ≠ j) (k : Inc f) : TurnAt p a i j f f r := by
  obtain ⟨l,hl,u,v⟩ := h
  intro X z s x d y w t q g m
  rw [succ_eq ((k.2 _ _).mp g).2] at q
  rw [succ_eq ((k.2 _ _).mp m).2]
  obtain ⟨_,t',l'⟩ := t.dec u hl q.1
  have b' := q.left e l'
  obtain ⟨_,t'',l''⟩ := t'.inc v t.info.1 b'.2.1
  exact ⟨_,t'',b'.right e l''⟩

theorem Twice.turn (h : Twice p a b i j) (e : i ≠ j) (k : Inc f) (t2 : Inc2 g) :
    TurnAt p a i j f g r := by
  obtain ⟨l,n,hl,hn,u,v,v'⟩ := h
  intro X z s x d y w t q g' m
  rw [succ_eq ((k.2 _ _).mp g').2] at q
  obtain ⟨_,_,m1,m2⟩ := (t2.2 _ _).mp m
  rw [succ_eq m2,succ_eq m1]
  obtain ⟨_,t',l'⟩ := t.dec u hl q.1
  have b' := q.left e l'
  obtain ⟨_,t'',l''⟩ := t'.inc v hn b'.2.1
  obtain ⟨_,t3,l3⟩ := t''.inc v' t.info.1 l''.1
  exact ⟨_,t3,b'.right e (changed l'' l3)⟩

theorem Split.turn (h : Split p a b c i j) (e : i ≠ j) (k : Inc f) (t2 : Inc2 g) :
    TurnAt p a i j g f r := by
  obtain ⟨l,n,hl,hn,u,v,v'⟩ := h
  intro X z s x d y w t q g' m
  rw [succ_eq ((k.2 _ _).mp m).2]
  obtain ⟨_,_,m1,m2⟩ := (t2.2 _ _).mp g'
  rw [succ_eq m2,succ_eq m1] at q
  obtain ⟨_,t',l'⟩ := t.dec u hl q.1
  obtain ⟨_,t'',l''⟩ := t'.dec v hn l'.1
  have b' := q.left e (changed l' l'')
  obtain ⟨_,t3,l3⟩ := t''.inc v' t.info.1 b'.2.1
  exact ⟨_,t3,b'.right e l3⟩
end
end InvariantsUniversality.Internal884.Machine

/-! ## Arithmetic -/

namespace InvariantsUniversality.Internal884.Machine
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {p q n m l a b d t f g r s i j k u v w x y z X Y c : M}


omit [ZF M] in
theorem PairState.swap (p : PairState r s i j x y) : PairState r s j i y x :=
  ⟨p.2.1,p.1,fun _ _ a b => p.2.2 _ _ b a⟩

/-- Unary computation using one zeroed temporary. -/
def Do (p a b i j x y : M) := ∀ X u r, At p X u a r → edge r i x → edge r j ∅ₘ →
  ∃ s, At p X u b s ∧ Change r s i y

theorem Do.thenDo (d : Do p a b i j x y) (l : Do p b c i j y z) (e : i ≠ j) :
    Do p a c i j x z := by
  intro X u r h v w
  obtain ⟨s,t,m⟩ := d _ _ _ h v w
  obtain ⟨q,k,g⟩ := l _ _ _ t m.1 (m.2 _ _ e.symm w)
  exact ⟨_,k,changed m g⟩

theorem Do.stay (j : M) (e : CodeAt p a (num 4) i b b) (hb : b ∈ₘ ωₘ) (x : M) :
    Do p a b i j x x := by
  intro X u r h v _
  exact ⟨_,h.ask e hb v ((Classical.em (x ∈ₘ X)).imp
    (fun q => ⟨q,rfl⟩) (fun q => ⟨q,rfl⟩)),id_change v⟩

theorem Do.inc (j : M) (e : CodeAt p a (num 2) i b b) (hb : b ∈ₘ ωₘ) (x : M) :
    Do p a b i j x (succ x) := fun _ _ _ h v _ => h.inc e hb v

theorem Do.dec (j : M) (e : CodeAt p a (num 3) i b c) (hb : b ∈ₘ ωₘ) (x : M) :
    Do p a b i j (succ x) x := fun _ _ _ h v _ => h.dec e hb v

theorem Do.zero (j : M) (e : CodeAt p a (num 3) i b c) (hc : c ∈ₘ ωₘ) :
    Do p a c i j ∅ₘ ∅ₘ := fun _ _ _ h v _ => ⟨_,h.zero e hc v,id_change v⟩

theorem Drain.run (h : Drain p a b i j) (e : i ≠ j) (hb : b ∈ₘ ωₘ)
    (t : At p X u a s) (w : PairState r s i j x ∅ₘ) :
    ∃ v, At p X u b v ∧ PairState r v i j ∅ₘ x := by
  obtain ⟨f,k⟩ := inc_exists (M:=M)
  obtain ⟨d,g,l⟩ := k.iter
  have xn := (t.info.2.val w.1).2
  obtain ⟨v,q,m⟩ := loop_run (r:=r) (h.turn e k) k.1 k.1 g X u _ xn s _ _ _
    t w (l _ xn) g _ (l _ xn)
  obtain ⟨_,_,o,_⟩ := h
  exact ⟨v,q.zero o hb m.1,m⟩

theorem twice_run (e : i ≠ j) (hb : b ∈ₘ ωₘ) (hc : c ∈ₘ ωₘ)
    (l : Twice p a b i j) (d : Drain p b c j i) (q : edge (dbl M) x y) :
    Do p a c i j x y := by
  intro X u r h v w
  obtain ⟨f,k⟩ := inc_exists (M:=M)
  obtain ⟨g,k2⟩ := inc2_exists (M:=M)
  obtain ⟨z,bz,t⟩ := k.iter
  have hn := (h.info.2.val v).2
  obtain ⟨s,p1,p2⟩ := loop_run (r:=r) (l.turn e k k2) k.1 k2.1 bz X u _ hn _ _ _ _
    h (pair_id v w) (t _ hn) k2.dbl_iter _ q
  obtain ⟨_,_,_,_,o,_⟩ := l
  obtain ⟨_,m,b'⟩ := d.run e.symm hc (p1.zero o hb p2.1) p2.swap
  exact ⟨_,m,b'.swap.close h.info.2 w⟩

theorem split_run {b' c' : M} (e : i ≠ j) (hb : b ∈ₘ ωₘ) (hc : c ∈ₘ ωₘ)
    (hb' : b' ∈ₘ ωₘ) (hc' : c' ∈ₘ ωₘ) (l : Split p a b c i j)
    (d : Drain p b b' j i) (d' : Drain p c c' j i) (bit : Bool) (x : Index M) :
    Do p a (if bit then c' else b') i j (push bit x).val x.val := by
  intro X u r h v w
  obtain ⟨f,k⟩ := inc_exists (M:=M)
  obtain ⟨g,k2⟩ := inc2_exists (M:=M)
  obtain ⟨z,bz,t⟩ := k.iter
  obtain ⟨l',bl,t'⟩ := k2.push_iter bit
  obtain ⟨s,p1,p2⟩ := loop_run (r:=r) (l.turn e k k2) k2.1 k.1 bl X u _ x.property _ _ _ _
    h (pair_id v w) (t' x) bz _ (t _ x.property)
  obtain ⟨_,_,hl,_,o,o',_⟩ := l
  have z0 : (low (⟨∅ₘ,zero_nat⟩ : Index M)).val = ∅ₘ :=
    twice_graph.1.2.2 _ _ _ (low_edge ⟨_,zero_nat⟩) twice_graph.2.1
  cases bit
  · change PairState _ _ _ _ (low _).val _ at p2
    rw [z0] at p2
    obtain ⟨_,m,b''⟩ := d.run e.symm hb' (p1.zero o hb p2.1) p2.swap
    exact ⟨_,m,b''.swap.close h.info.2 w⟩
  · change PairState _ _ _ _ (succ (low _).val) _ at p2
    rw [z0] at p2
    obtain ⟨_,q,g'⟩ := p1.dec o hl p2.1
    obtain ⟨_,m,b''⟩ := d'.run e.symm hc' (q.zero o' hc g'.1) (p2.left e g').swap
    exact ⟨_,m,b''.swap.close h.info.2 w⟩
end
end InvariantsUniversality.Internal884.Machine

/-! ## Emit -/

namespace InvariantsUniversality.Internal884.Machine
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {p q n m l a b d t f g r s i j k u v w x y z X Y c : M}


theorem fork {S : M → Prop} {L : M → M → M → Prop} {T V : M → M → Prop}
    (first : ∀ b c, b ∈ₘ ωₘ → c ∈ₘ ωₘ → Build a (L b c))
    (left : ∀ b, b ∈ₘ ωₘ → Build b (T b)) (right : ∀ c, c ∈ₘ ωₘ → Build c (V c))
    (f : ∀ b c, b ∈ₘ ωₘ → c ∈ₘ ωₘ → ∀ P, L b c P → T b P → V c P → S P) :
    Build a S := by
  refine link (L:=fun b P => ∃ c, c ∈ₘ ωₘ ∧ L b c P ∧ V c P) (R:=T) ?_ left ?_
  · exact fun b hb => link (L:=L b) (R:=V) (fun c hc => first b c hb hc)
      right (fun _ hc _ u v => ⟨_,hc,u,v⟩)
  · rintro b hb P ⟨c,hc,l,v⟩ t
    exact f _ _ hb hc P l t v

/-- The two register numbers are distinct internal naturals. -/
def PairOK (i j : M) := i ∈ₘ ωₘ ∧ j ∈ₘ ωₘ ∧ ¬ i = j
def Pop (p a b c i j : M) := ∀ d : Bool, ∀ x : Index M,
    Do p a (if d then c else b) i j (push d x).val x.val
def Push (p a b i j : M) (d : Bool) :=
    ∀ x : Index M, Do p a b i j x.val (push d x).val

theorem pop_emit (e : PairOK i j) (ha : a ∈ₘ ωₘ) (hb : b ∈ₘ ωₘ) (hc : c ∈ₘ ωₘ) :
    Build a (fun P => Pop P a b c i j) :=
  fork (L:=fun l k P => Split P a l k i j) (T:=fun l P => Drain P l b j i)
    (V:=fun l P => Drain P l c j i)
    (fun _ _ l k => split_code e.1 e.2.1 ha l k)
    (fun _ l => drain_code e.2.1 e.1 l hb) (fun _ l => drain_code e.2.1 e.1 l hc)
    (fun _ _ l k _ t u v => split_run e.2.2 l k hb hc t u v)

def DoubleIt (p a b i j : M) :=
  ∀ x y, edge (dbl M) x y → Do p a b i j x y

theorem double_emit (e : PairOK i j) (ha : a ∈ₘ ωₘ) (hb : b ∈ₘ ωₘ) :
    Build a (fun P => DoubleIt P a b i j) :=
  link (L:=fun l P => Twice P a l i j) (R:=fun l P => Drain P l b j i)
    (fun _ hl => twice_code e.1 e.2.1 ha hl)
    (fun _ hl => drain_code e.2.1 e.1 hl hb)
    (fun _ hl _ t u _ _ => twice_run e.2.2 hl hb t u)

theorem push_emit (e : PairOK i j) (ha : a ∈ₘ ωₘ) (hb : b ∈ₘ ωₘ) (d : Bool) :
    Build a (fun P => Push P a b i j d) := by
  cases d
  · exact (double_emit e ha hb).map fun _ t x => t _ _ (low_edge x)
  · exact link (L:=fun l P => DoubleIt P a l i j)
      (R:=fun l P => CodeAt P l (num 2) i b b)
      (fun _ hl => double_emit e ha hl) (fun _ _ => inc_code e.1 hb _)
      (fun _ _ _ t q x => (t _ _ (low_edge x)).thenDo (Do.inc _ q hb _) e.2.2)

def Action (p a b i j : M) (F : Index M → Index M) :=
    ∀ x : Index M, Do p a b i j x.val (F x).val
def Comp (i j : M) (F : Index M → Index M) :=
    ∀ a b : M, a ∈ₘ ωₘ → b ∈ₘ ωₘ → Build a (fun P => Action P a b i j F)

theorem push_comp (e : PairOK i j) (d : Bool) : Comp i j (push d) :=
  fun _ _ ha hb => push_emit e ha hb d

theorem comp_id (e : PairOK i j) : Comp i j id := by
  intro a b _ hb
  exact (code (num_lt (by decide : 4 < 5)) e.1 hb hb a).map fun _ l _ => Do.stay _ l hb _

theorem combine {F G : Index M → Index M} (e : PairOK i j) (l : Comp i j F)
    (r : Comp i j G) : Comp i j (fun x => G (F x)) := by
  intro a b ha hb
  exact link (L:=fun k P => Action P a k i j F) (R:=fun k P => Action P k b i j G)
    (fun _ hk => l _ _ ha hk) (fun _ hk => r _ _ hk hb)
    (fun _ _ _ u v x => (u x).thenDo (v _) e.2.2)

theorem by_bit {F : Index M → Index M} (e : PairOK i j)
    (l : ∀ d, Comp i j (fun x => F (push d x))) : Comp i j F := by
  intro a b ha hb
  refine fork (L:=fun k m P => Pop P a k m i j)
    (T:=fun k P => Action P k b i j (fun x => F (push false x)))
    (V:=fun k P => Action P k b i j (fun x => F (push true x)))
    (fun _ _ hk hm => pop_emit e ha hk hm)
    (fun _ hk => l false _ _ hk hb) (fun _ hk => l true _ _ hk hb) ?_
  intro k m _ _ P t u v x
  obtain ⟨d,y,rfl⟩ := Column.split x
  cases d
  · exact (t false y).thenDo (u _) e.2.2
  · exact (t true y).thenDo (v _) e.2.2

theorem cone_comp (e : PairOK i j) (w : List Bool) : Comp i j (cone w) := by
  induction w with
  | nil => exact push_comp e true
  | cons b p ih =>
    have k := combine e ih (push_comp e b)
    exact k

theorem skip_comp (e : PairOK i j) (w : List Bool) : Comp i j (skip w) := by
  induction w with
  | nil => exact push_comp e false
  | cons b p ih =>
    apply by_bit e
    intro d
    by_cases l : d = b
    · simp only [skip_push,ite_eq_left l]
      exact combine e ih (push_comp e d)
    · simp only [skip_push,ite_eq_right l]
      exact push_comp e d
end
end InvariantsUniversality.Internal884.Machine

/-! ## Trees -/

namespace InvariantsUniversality.Internal884.Machine
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {p q n m l a b d t f g r s i j k u v w x y z X Y c : M}

theorem by_chart (e : PairOK i j) (w : List Bool) (F : Index M → Index M)
    (h : Comp i j (fun x => F (cone w x))) (k : Comp i j (fun x => F (skip w x))) :
    Comp i j F := by
  induction w generalizing F with
  | nil =>
    apply by_bit e
    rintro (_|_)
    · exact k
    · exact h
  | cons b w ih =>
    apply by_bit e
    intro d
    have v := combine e (push_comp e d) k
    by_cases l : d = b
    · subst d
      apply ih
      · exact h
      · simp only [skip_push] at v
        exact v
    · simp only [skip_push,ite_eq_right l] at v
      exact v

theorem tree_comp (e : PairOK i j) (s : Letter) : Comp i j (move s) := by
  apply by_chart e (tag (rev s))
  · have t : (fun x : Index M => move s (cone (tag (rev s)) x)) = parent (rev s) :=
      funext fun x => route_unique (moves _ _) (.inr ⟨x,rfl,rfl⟩)
    rw [t]
    exact skip_comp e _
  · have t : (fun x : Index M => move s (skip (tag (rev s)) x)) = child s :=
      funext fun x => route_unique (moves _ _) (.inl ⟨x,rfl,rfl⟩)
    rw [t]
    exact cone_comp e _

def nxt (x : Index M) : Index M := ⟨succ x.val,next_nat x.property⟩
def origin (M : Type u) [lang.Structure M] [ZF M] : Index M := ⟨∅ₘ,zero_nat⟩

theorem inc_comp (e : PairOK i j) : Comp i j nxt := by
  intro a b _ hb
  exact (inc_code e.1 hb a).map fun _ k x => Do.inc _ k hb x.val

theorem by_zero (e : PairOK i j) {F G : Index M → Index M}
    (z : Comp i j G) (eq : F (origin M) = G (origin M))
    (s : Comp i j (fun x => F (nxt x))) : Comp i j F := by
  intro a b ha hb
  refine fork (L:=fun k l P => CodeAt P a (num 3) i k l)
    (T:=fun k P => Action P k b i j (fun x => F (nxt x)))
    (V:=fun l P => Action P l b i j G) (fun _ _ hk hl => dec_code e.1 hk hl _)
    (fun _ hk => s _ _ hk hb) (fun _ hl => z _ _ hl hb) ?_
  intro k l hk hl P p q r x
  rcases nat_cases _ x.property with h|⟨v,hv,u⟩
  · rw [show x = origin M from Subtype.ext h,eq]
    exact (Do.zero _ p hl).thenDo (r (origin M)) e.2.2
  · rw [show x = nxt ⟨v,hv⟩ from Subtype.ext (succ_eq u)]
    exact (Do.dec _ p hk v).thenDo (q ⟨v,hv⟩) e.2.2

def forward (x : Index M) : Index M :=
  ⟨(tick_total x.property).choose,(tick_total x.property).choose_spec.1⟩

def retreat (x : Index M) : Index M :=
  ⟨(tick_onto x.property).choose,(tick_onto x.property).choose_spec.1⟩

theorem fwd (x : Index M) : Tick x.val (forward x).val := (tick_total x.property).choose_spec.2
theorem bwd (x : Index M) : Tick (retreat x).val x.val := (tick_onto x.property).choose_spec.2

theorem pos_tick (x : Index M) : Tick (push false x).val (push false (nxt x)).val :=
  .inl ⟨_,_,low_edge x,mem_succ _,low_edge (nxt x)⟩

theorem neg_tick (x : Index M) : Tick (push true (nxt x)).val (push true x).val :=
  .inr (.inr ⟨_,_,_,_,mem_succ _,low_edge (nxt x),mem_succ _,low_edge x,mem_succ _⟩)

theorem origin_low : (low (origin M)).val = ∅ₘ :=
  twice_graph.1.2.2 _ _ _ (low_edge (origin M)) twice_graph.2.1

theorem cross_tick : Tick (push true (origin M)).val (push false (origin M)).val :=
  .inr (.inl ⟨congrArg succ origin_low,origin_low⟩)

theorem forward_comp (e : PairOK i j) : Comp i j forward := by
  apply by_bit e
  rintro (_|_)
  · have v := combine e (inc_comp e) (push_comp e false)
    have q : (fun x : Index M => forward (push false x)) = fun x => push false (nxt x) :=
      funext fun x => Subtype.ext (tick_unique (fwd _) (pos_tick x))
    rw [q]
    exact v
  · apply by_zero e (push_comp e false)
    · exact Subtype.ext (tick_unique (fwd _) cross_tick)
    · have q : (fun x : Index M => forward (push true (nxt x))) = push true :=
        funext fun x => Subtype.ext (tick_unique (fwd _) (neg_tick x))
      change Comp i j (fun x => forward (push true (nxt x)))
      rw [q]
      exact push_comp e _

theorem retreat_comp (e : PairOK i j) : Comp i j retreat := by
  apply by_bit e
  rintro (_|_)
  · apply by_zero e (push_comp e true)
    · exact Subtype.ext (tick_inj (bwd _) cross_tick)
    · have q : (fun x : Index M => retreat (push false (nxt x))) = push false :=
        funext fun x => Subtype.ext (tick_inj (bwd _) (pos_tick x))
      change Comp i j (fun x => retreat (push false (nxt x)))
      rw [q]
      exact push_comp e _
  · have v := combine e (inc_comp e) (push_comp e true)
    have q : (fun x : Index M => retreat (push true x)) = fun x => push true (nxt x) :=
      funext fun x => Subtype.ext (tick_inj (bwd _) (neg_tick x))
    rw [q]
    exact v
end
end InvariantsUniversality.Internal884.Machine

/-! ## Cell -/

namespace InvariantsUniversality.Internal884.Machine
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {p q n m l a b d t f g r s i j k u v w x y z X Y c : M}


def Triple (i j k : M) := PairOK i k ∧ PairOK j k ∧ ¬ i = j

theorem PairState.tmp (h : PairState r s i j x y) (w : Triple i j k)
    (e : edge r k ∅ₘ) : edge s k ∅ₘ :=
  h.2.2 _ _ (Ne.symm w.1.2.2) (Ne.symm w.2.1.2.2) e

def DecodeLoop (p a b i j k : M) := ∃ c, c ∈ₘ ωₘ ∧
  Pop p a c b i k ∧ CodeAt p c (num 2) j a a

def EncodeLoop (p a b i j k : M) := ∃ c, c ∈ₘ ωₘ ∧
  CodeAt p a (num 3) j c b ∧ DoubleIt p c a i k

theorem decoder (e : Triple i j k) (ha : a ∈ₘ ωₘ) (hb : b ∈ₘ ωₘ) :
    Build a (fun P => DecodeLoop P a b i j k) :=
  link (L:=fun c P => Pop P a c b i k) (R:=fun c P => CodeAt P c (num 2) j a a)
    (fun _ hc => pop_emit e.1 ha hc hb) (fun _ _ => inc_code e.2.1.1 ha _)
    (fun _ hc _ v w => ⟨_,hc,v,w⟩)

theorem encoder (e : Triple i j k) (ha : a ∈ₘ ωₘ) (hb : b ∈ₘ ωₘ) :
    Build a (fun P => EncodeLoop P a b i j k) :=
  link (L:=fun c P => CodeAt P a (num 3) j c b) (R:=fun c P => DoubleIt P c a i k)
    (fun _ hc => dec_code e.2.1.1 hc hb _) (fun _ hc => double_emit e.1 hc ha)
    (fun _ hc _ v w => ⟨_,hc,v,w⟩)

theorem DecodeLoop.turn (h : DecodeLoop p a b i j k) (e : Triple i j k)
    (z : edge r k ∅ₘ) (g : Inc f) : TurnAt p a i j (dbl M) f r := by
  obtain ⟨_,_,o,l⟩ := h
  intro X u s x v y w t d b' m
  rw [succ_eq ((g.2 _ _).mp m).2]
  let a' : Index M := ⟨x,(twice_graph.1.val b').1⟩
  rw [twice_graph.1.2.2 _ _ _ b' (low_edge a')] at d
  obtain ⟨_,q,k'⟩ := o false a' _ _ _ t d.1 (d.tmp e z)
  have d' := d.left e.2.2 k'
  obtain ⟨_,q',l'⟩ := q.inc l t.info.1 d'.2.1
  exact ⟨_,q',d'.right e.2.2 l'⟩

theorem EncodeLoop.turn (h : EncodeLoop p a b i j k) (e : Triple i j k)
    (z : edge r k ∅ₘ) (g : Inc f) : TurnAt p a j i f (dbl M) r := by
  obtain ⟨_,hc,l,o⟩ := h
  intro X u s x v y w t d b' m
  rw [succ_eq ((g.2 _ _).mp b').2] at d
  obtain ⟨_,q,l'⟩ := t.dec l hc d.1
  have d' := d.left (Ne.symm e.2.2) l'
  obtain ⟨_,q',k'⟩ := o _ _ m _ _ _ q d'.2.1 (d'.swap.tmp e z)
  exact ⟨_,q',d'.right (Ne.symm e.2.2) k'⟩

theorem DecodeLoop.run (h : DecodeLoop p a b i j k) (e : Triple i j k)
    (t : At p X u a s) (z : edge r k ∅ₘ) (w : PairState r s i j (succ x) ∅ₘ)
    (l : Cell n y x) : ∃ q, At p X u b q ∧ PairState r q i j y n := by
  obtain ⟨v,hv,m,d,g,ym,md,o,v'⟩ := l
  rw [succ_eq hv] at v'
  have hn := (o.1.val v').1
  obtain ⟨f,hf⟩ := inc_exists (M:=M)
  obtain ⟨fg,gg,ig⟩ := hf.iter
  obtain ⟨s',q,w'⟩ := loop_run (h.turn e z hf) twice_graph.1 hf.1 o X u _ hn
    _ _ _ _ t w v' gg _ (ig _ hn)
  obtain ⟨_,_,pop,_⟩ := h
  let x' : Index M := ⟨y,(twice_graph.1.val ym).1⟩
  rw [succ_eq md,twice_graph.1.2.2 _ _ _ ym (low_edge x')] at w'
  obtain ⟨_,l,h'⟩ := pop true x' _ _ _ q w'.1 (w'.tmp e z)
  exact ⟨_,l,w'.left e.2.2 h'⟩

theorem EncodeLoop.run (h : EncodeLoop p a b i j k) (e : Triple i j k) (hb : b ∈ₘ ωₘ)
    (t : At p X u a s) (z : edge r k ∅ₘ) (y' : Index M)
    (w : PairState r s i j (push true y').val n)
    (l : Cell n y'.val x) : ∃ q, At p X u b q ∧ PairState r q i j (succ x) ∅ₘ := by
  obtain ⟨v,hv,m,d,g,ym,md,o,v'⟩ := l
  rw [succ_eq hv] at v'
  have hn := (o.1.val v').1
  obtain ⟨f,hf⟩ := inc_exists (M:=M)
  obtain ⟨fg,gg,ig⟩ := hf.iter
  rw [succ_eq md,twice_graph.1.2.2 _ _ _ ym (low_edge y')] at o
  obtain ⟨_,q,w'⟩ := loop_run (h.turn e z hf) hf.1 twice_graph.1 gg X u _ hn
    _ _ _ _ t w.swap (ig _ hn) o _ v'
  obtain ⟨_,_,c,_⟩ := h
  exact ⟨_,q.zero c hb w'.1,w'.swap⟩
end
end InvariantsUniversality.Internal884.Machine

/-! ## Transform -/

namespace InvariantsUniversality.Internal884.Machine
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {p q n m l a b d t f g r s i j k u v w x y z X Y c : M}


def Seq (F G : M → M → M → Prop) (p a b : M) := ∃ l, l ∈ₘ ωₘ ∧ F p a l ∧ G p l b
def Has (F : M → M → M → Prop) :=
  ∀ a b, a ∈ₘ ωₘ → b ∈ₘ ωₘ → Build a (fun P => F P a b)
theorem Has.seq {F G : M → M → M → Prop} (u : Has F) (v : Has G) : Has (Seq F G) :=
  fun a b ha hb => link (L:=fun l P => F P a l) (R:=fun l P => G P l b)
    (fun _ hl => u _ _ ha hl) (fun _ hl => v _ _ hl hb)
    (fun _ hl _ x y => ⟨_,hl,x,y⟩)

def RowCode (i j k : M) (F G : Index M → Index M) :=
  Seq (fun P a b => CodeAt P a (num 2) i b b)
  (Seq (fun P a b => DecodeLoop P a b i j k)
  (Seq (fun P a b => Action P a b i k F)
  (Seq (fun P a b => Action P a b j k G)
  (Seq (fun P a b => Push P a b i k true)
  (Seq (fun P a b => EncodeLoop P a b i j k)
       (fun P a b => CodeAt P a (num 3) i b b))))))

theorem row_code (e : Triple i j k) {F G : Index M → Index M}
    (hf : Comp i k F) (hg : Comp j k G) : Has (RowCode i j k F G) := by
  unfold RowCode
  refine Has.seq (fun _ _ _ hb => inc_code e.1.1 hb _) ?_
  refine Has.seq (fun _ _ ha hb => decoder e ha hb) ?_
  refine Has.seq hf ?_
  refine Has.seq hg ?_
  refine Has.seq (fun _ _ ha hb => push_emit e.1 ha hb true) ?_
  exact Has.seq (fun _ _ ha hb => encoder e ha hb) (fun _ _ _ hb => dec_code e.1.1 hb hb _)

def Calculate (p a b i j k x y : M) :=
  ∀ X u r, At p X u a r → edge r i x → edge r j ∅ₘ → edge r k ∅ₘ →
    ∃ s, At p X u b s ∧ Change r s i y

theorem Do.calc (j : M) (o : Do p a b i k x y) : Calculate p a b i j k x y :=
  fun X u r t h _ => o X u r t h

theorem Calculate.thenCalc (e : Triple i j k) (v : Calculate p a b i j k x y)
    (w : Calculate p b c i j k y z) : Calculate p a c i j k x z := by
  intro X u r t h l m
  obtain ⟨s,g,a'⟩ := v _ _ _ t h l m
  obtain ⟨_,g',b'⟩ := w _ _ _ g a'.1 (a'.2 _ _ (Ne.symm e.2.2) l)
    (a'.2 _ _ (Ne.symm e.1.2.2) m)
  exact ⟨_,g',changed a' b'⟩

theorem row_run (e : Triple i j k) (hb : b ∈ₘ ωₘ) {F G : Index M → Index M}
    (l : RowCode i j k F G p a b) (v w : Index M)
    (s : Cell w.val v.val x) (t : Cell (G w).val (F v).val y) :
    Calculate p a b i j k x y := by
  intro X u r h hx hj hk
  obtain ⟨_,ha,o,_,_,d,_,_,m,_,_,n,_,_,q,_,hb',z,l'⟩ := l
  obtain ⟨_,h1,x1⟩ := h.inc o ha hx
  obtain ⟨_,h2,x2⟩ := d.run e h1 hk ((pair_id hx hj).left e.2.2 x1) s
  obtain ⟨_,h3,x3⟩ := m v _ _ _ h2 x2.1 (x2.tmp e hk)
  have p3 := x2.left e.2.2 x3
  obtain ⟨_,h4,x4⟩ := n w _ _ _ h3 p3.2.1 (p3.tmp e hk)
  have p4 := p3.right e.2.2 x4
  obtain ⟨_,h5,x5⟩ := q (F v) _ _ _ h4 p4.1 (p4.tmp e hk)
  obtain ⟨_,h6,x6⟩ := z.run e hb' h5 hk _ (p4.left e.2.2 x5) t
  obtain ⟨_,h7,x7⟩ := h6.dec l' hb x6.1
  exact ⟨_,h7,(x6.left e.2.2 x7).close h.info.2 hj⟩

def JoinedCode (i j k : M) (F G : Index M → Index M) (p a b : M) :=
  ∃ l n, l ∈ₘ ωₘ ∧ n ∈ₘ ωₘ ∧ Pop p a l n i k ∧ Push p l b i k false ∧
  Seq (RowCode i j k F G) (fun P a b => Push P a b i k true) p n b

theorem joined_code (e : Triple i j k) {F G : Index M → Index M}
    (hf : Comp i k F) (hg : Comp j k G) : Has (JoinedCode i j k F G) := by
  intro a b ha hb
  have h : Has (fun P a b => Push P a b i k true) :=
    fun _ _ u v => push_emit e.1 u v true
  exact fork (L:=fun l n P => Pop P a l n i k) (T:=fun l P => Push P l b i k false)
    (V:=fun n P => Seq (RowCode i j k F G) (fun P a b => Push P a b i k true) P n b)
    (fun _ _ u v => pop_emit e.1 ha u v)
    (fun _ u => push_emit e.1 u hb false) (fun _ v => (row_code e hf hg).seq h _ _ v hb)
    (fun _ _ u v _ q r w => ⟨_,_,u,v,q,r,w⟩)

theorem joined_even {F G : Index M → Index M}
    (e : Triple i j k) (h : JoinedCode i j k F G p a b) (w : Light x) :
    Calculate p a b i j k x x := by
  obtain ⟨_,_,_,_,o,t,_⟩ := h
  obtain ⟨v,l⟩ := w
  let d : Index M := ⟨v,(twice_graph.1.val l).1⟩
  rw [twice_graph.1.2.2 _ _ _ l (low_edge d)]
  exact ((o false d).thenDo (t d) e.1.2.2).calc j

theorem joined_odd {F G : Index M → Index M}
    (e : Triple i j k) (h : JoinedCode i j k F G p a b)
    (u v : Index M) (o : Cell v.val u.val x) (t : Cell (G v).val (F u).val y)
    (l : edge (dbl M) x n) (w : edge (dbl M) y m) :
    Calculate p a b i j k (succ n) (succ m) := by
  obtain ⟨_,_,_,_,d,_,_,hb,r,q⟩ := h
  let x' : Index M := ⟨x,(twice_graph.1.val l).1⟩
  let y' : Index M := ⟨y,(twice_graph.1.val w).1⟩
  rw [twice_graph.1.2.2 _ _ _ l (low_edge x'),twice_graph.1.2.2 _ _ _ w (low_edge y')]
  exact Calculate.thenCalc e ((d true x').calc j)
    (Calculate.thenCalc e (row_run e hb r u v o t) ((q y').calc j))

def Transform (g p a b i j k : M) := ∀ x y, edge g x y → Calculate p a b i j k x y
def Executable (g : M) := ∀ i j k, Triple i j k →
  Has (fun P a b => Transform g P a b i j k)

theorem tick_nat (h : Tick x y) : x ∈ₘ ωₘ ∧ y ∈ₘ ωₘ := by
  rcases h with ⟨_,_,a,_,b⟩|⟨rfl,rfl⟩|⟨_,_,_,_,_,a,c,b,d⟩
  · exact ⟨(twice_graph.1.val a).2,(twice_graph.1.val b).2⟩
  · exact ⟨num_nat _,zero_nat⟩
  · rw [succ_eq c,succ_eq d]
    exact ⟨next_nat (twice_graph.1.val a).2,next_nat (twice_graph.1.val b).2⟩

theorem query_exec {d : Letter} (h : QueryGraph g d) : Executable g := by
  intro i j k e a b ha hb
  apply (joined_code e (tree_comp e.1 d) (forward_comp e.2.1) _ _ ha hb).map
  intro P p x y l
  rcases (h.2 _ _).mp l with ⟨v,rfl⟩|⟨_,_,_,_,u,v,w,t,i',j',z,q,r,s⟩
  · exact joined_even e p v
  rw [succ_eq v,succ_eq t]
  let n' : Index M := ⟨i',(tick_nat r).1⟩
  rw [tick_unique r (fwd n')] at s
  exact joined_odd e p z n' q s u w

theorem inverse_exec {d : Letter} (h : QueryGraph g d)
    (inv : ∀ x y, edge f y x ↔ edge g x y) : Executable f := by
  intro i j k e a b ha hb
  apply (joined_code e (tree_comp e.1 (rev d)) (retreat_comp e.2.1) _ _ ha hb).map
  intro P p x y l
  rcases (h.2 _ _).mp ((inv _ _).mp l) with ⟨v,rfl⟩|⟨_,_,_,_,u,v,w,t,i',j',z,q,r,s⟩
  · exact joined_even e p v
  rw [succ_eq v,succ_eq t]
  let n' : Index M := ⟨j',(tick_nat r).2⟩
  rw [tick_inj r (bwd n')] at q
  refine joined_odd e p (move d z) n' s ?_ w u
  rw [undo]
  exact q
end
end InvariantsUniversality.Internal884.Machine

/-! ## Branch -/

namespace InvariantsUniversality.Internal884.Machine
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {p q n m l a b d t f g r s i j k u v w x y z X Y c : M}


def Branch (g p a b c i j k : M) :=
  ∀ X u r x y d, At p X u a r → edge r i x → edge r j ∅ₘ → edge r k ∅ₘ →
    edge g x y → ((y ∈ₘ X ∧ d = b) ∨ (¬ y ∈ₘ X ∧ d = c)) → At p X u d r

def Inverse (g f : M) := ∀ x y, edge f y x ↔ edge g x y

theorem branch_emit (hg : Executable g) (hf : Executable f) (v : Inverse g f)
    (e : Triple i j k) (ha : a ∈ₘ ωₘ) (hb : b ∈ₘ ωₘ) (hc : c ∈ₘ ωₘ) :
    Build a (fun P => Branch g P a b c i j k) := by
  let R := fun w P => ∃ l n, l ∈ₘ ωₘ ∧ n ∈ₘ ωₘ ∧ CodeAt P w (num 4) i l n ∧
      Transform f P l b i j k ∧ Transform f P n c i j k
  refine link (L:=fun w P => Transform g P a w i j k) (R:=R)
    (fun _ hw => hg _ _ _ e _ _ ha hw) ?_ ?_
  · intro w _
    exact fork (L:=fun l n P => CodeAt P w (num 4) i l n)
      (T:=fun l P => Transform f P l b i j k) (V:=fun n P => Transform f P n c i j k)
      (fun _ _ hl hn => code (num_lt (by decide : 4 < 5)) e.1.1 hl hn _)
      (fun _ hl => hf _ _ _ e _ _ hl hb) (fun _ hn => hf _ _ _ e _ _ hn hc)
      (fun _ _ hl hn _ a' u w' => ⟨_,_,hl,hn,a',u,w'⟩)
  rintro w _ P t ⟨l,n,hl,hn,o,s,s'⟩ X u r x y d h a' z z' b' m
  obtain ⟨q,bq,gq⟩ := t _ _ b' _ _ _ h a' z z'
  have zj := gq.2 _ _ (Ne.symm e.2.2) z
  have zk := gq.2 _ _ (Ne.symm e.1.2.2) z'
  have p' := (v _ _).mpr b'
  rcases m with ⟨d',rfl⟩|⟨d',rfl⟩
  · have ask := bq.ask o hl gq.1 (.inl ⟨d',rfl⟩)
    obtain ⟨_,u',y'⟩ := s _ _ p' _ _ _ ask gq.1 zj zk
    rwa [change_eq h.info.2 u'.info.2 a' (changed gq y')]
  · have ask := bq.ask o hn gq.1 (.inr ⟨d',rfl⟩)
    obtain ⟨_,u',y'⟩ := s' _ _ p' _ _ _ ask gq.1 zj zk
    rwa [change_eq h.info.2 u'.info.2 a' (changed gq y')]

def Source (p n : M) := n ∈ₘ ωₘ ∧ Graph p n Instruction

theorem instruction_at (h : Source p n) (v : a ∈ₘ n) :
    ∃ t i y z, CodeAt p a t i y z ∧ t ∈ₘ num 5 ∧ i ∈ₘ ωₘ ∧ y ∈ₘ ωₘ ∧ z ∈ₘ ωₘ := by
  obtain ⟨l,r⟩ := h.2.2.1 _ v
  obtain ⟨_,_,_,_,_,_,t,i,y,z,e,f,g⟩ := (Graph.typed h.2 r).2
  exact ⟨_,_,_,_,⟨_,_,_,r,g,f,e⟩,t,i,y,z⟩

theorem code_unique {t' i' y' z' : M} (h : Functional p)
    (l : CodeAt p a t i y z) (w : CodeAt p a t' i' y' z') :
    t = t' ∧ i = i' ∧ y = y' ∧ z = z' := by
  obtain ⟨_,_,_,l',v,g,e⟩ := l
  obtain ⟨_,_,_,w',v',g',e'⟩ := w
  obtain rfl := h _ _ _ l' w'
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp v).symm.trans (op_spec.mp v'))
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp g).symm.trans (op_spec.mp g'))
  exact ⟨rfl,rfl,op_inj ((op_spec.mp e).symm.trans (op_spec.mp e'))⟩

theorem pc_valid (h : Source p n) (l : CodeAt p a t i y z) : a ∈ₘ n := by
  obtain ⟨_,_,_,e,_⟩ := l
  exact (Graph.typed h.2 e).1

def Spare (p j k : M) := PairOK ∅ₘ j ∧ PairOK ∅ₘ k ∧ ¬ j = k ∧
  ∀ a t i y z, CodeAt p a t i y z → Triple i j k

theorem spare_exists (h : Source p n) : ∃ j k, Spare p j k := by
  have t : ∀ l, l ∈ₘ ωₘ → ∃ b, b ∈ₘ ωₘ ∧ ∅ₘ ∈ₘ b ∧
      ∀ a t i y z, a ∈ₘ l → CodeAt p a t i y z → i ∈ₘ b := by
    refine omega_induction (fun l => ∃ b, b ∈ₘ ωₘ ∧ ∅ₘ ∈ₘ b ∧
        ∀ a t i y z, a ∈ₘ l → CodeAt p a t i y z → i ∈ₘ b)
      (by iu884_formula) ⟨_,next_nat zero_nat,successor_mem _,fun _ _ _ _ _ l => (zero _ l).elim⟩ ?_
    rintro a _ ⟨b,hb,d,w⟩
    by_cases l : a ∈ₘ n
    · obtain ⟨_,_,_,_,q,_,hi,_,_⟩ := instruction_at h l
      obtain ⟨m,hm,v,u⟩ := common_bound hb (next_nat hi)
      refine ⟨_,hm,v _ d,?_⟩
      intro i t j y z b' e
      rcases (mem_succ _ _).mp b' with k'|rfl
      · exact v _ (w _ _ _ _ _ k' e)
      · rw [(code_unique h.2.2.2 e q).2.1]
        exact u _ (successor_mem _)
    refine ⟨_,hb,d,?_⟩
    intro i t j y z b' e
    rcases (mem_succ _ _).mp b' with k'|rfl
    · exact w _ _ _ _ _ k' e
    · exact (l (pc_valid h e)).elim
  obtain ⟨j,hj,u,l⟩ := t _ h.1
  have ne {x y : M} (e : x ∈ₘ y) : x ≠ y := fun v => mem_irrefl _ (v ▸ e)
  have h' : PairOK j (succ j) := ⟨hj,next_nat hj,ne (successor_mem _)⟩
  refine ⟨j,succ j,⟨zero_nat,hj,ne u⟩,⟨zero_nat,next_nat hj,
    ne ((mem_succ _ _).mpr (.inl u))⟩,h'.2.2,?_⟩
  intro a t i y z e
  have v := l _ _ _ _ _ (pc_valid h e) e
  exact ⟨⟨nat_sub _ hj _ v,next_nat hj,ne ((mem_succ _ _).mpr (.inl v))⟩,h',ne v⟩
end
end InvariantsUniversality.Internal884.Machine

/-! ## Compile -/

namespace InvariantsUniversality.Internal884.Machine
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {p q n m l a b d t f g r s i j k u v w x y z X Y c : M}


def Translation (p P g j k a : M) :=
  ∀ t i y z b u v, CodeAt p a t i y z → IsSucc a b → IsSucc y u → IsSucc z v →
    ((¬t = num 4 ∧ CodeAt P b t i u v) ∨ (t = num 4 ∧ Branch g P b u v i j k))

theorem single (h : Source p n) (s : Spare p j k)
    (hg : Executable g) (hf : Executable f) (v : Inverse g f) (ha : a ∈ₘ n) :
    Build (succ a) (fun P => Translation p P g j k a) := by
  obtain ⟨t,i,y,z,c,ht,hi,hy,hz⟩ := instruction_at h ha
  by_cases e : t = num 4
  · apply (branch_emit hg hf v (s.2.2.2 _ _ _ _ _ c)
      (next_nat (nat_sub _ h.1 _ ha)) (next_nat hy) (next_nat hz)).map
    intro P u t' i' y' z' b l m q w w' w''
    obtain ⟨rfl,rfl,rfl,rfl⟩ := code_unique h.2.2.2 c q
    rw [succ_eq w,succ_eq w',succ_eq w'']
    exact .inr ⟨e,u⟩
  · apply (code ht hi (next_nat hy) (next_nat hz) (succ a)).map
    intro P u t' i' y' z' b l m q w w' w''
    obtain ⟨rfl,rfl,rfl,rfl⟩ := code_unique h.2.2.2 c q
    rw [succ_eq w,succ_eq w',succ_eq w'']
    exact .inl ⟨e,u⟩

/-- Label 0 computes the input permutation, label succ a simulates a.
Temporary blocks sit above all these entry labels. -/
def Progress (p n g d j k l : M) :=
  ∃ q m, Ready q m ∧ Sub n m ∧
    (∀ a b, a ∈ₘ n → IsSucc a b → b ∈ₘ m) ∧
    (∀ a b, a ∈ₘ n → ¬a ∈ₘ l → IsSucc a b → Hole q b) ∧
    ∀ P, Sub q P → Transform d P ∅ₘ (num 1) ∅ₘ j k ∧
      ∀ a, a ∈ₘ n → a ∈ₘ l → Translation p P g j k a

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem progress_all (h : Source p n) (s : Spare p j k)
    (hg : Executable g) (hf : Executable f) (v : Inverse g f) (hd : Executable d) :
    ∀ l, l ∈ₘ ωₘ → Progress p n g d j k l := by
  refine omega_induction (Progress p n g d j k) (by iu884_formula) ?_ ?_
  · have e : Triple ∅ₘ j k := ⟨s.2.1,⟨s.1.2.1,s.2.1.2.1,s.2.2.1⟩,s.1.2.2⟩
    let N := succ (succ n)
    have hn : N ∈ₘ ωₘ := next_nat (next_nat h.1)
    have n0 : (∅ₘ : M) ∈ₘ N :=
      (mem_succ _ _).mpr ((nat_top _ hn _ (successor_mem _)).elim
        (fun q => (succ_ne_zero _ q).elim) Or.inl)
    obtain ⟨q,m,u,w⟩ := hd _ _ _ e _ _ zero_nat (num_nat 1) ∅ₘ N (Ready.empty hn) n0
      (fun _ k => zero _ (edge_iff.mp k))
    have sub : Sub n N := fun _ a => (mem_succ _ _).mpr (.inl ((mem_succ _ _).mpr (.inl a)))
    have r (a b : M) (l : a ∈ₘ n) (t : IsSucc a b) : b ∈ₘ N := by
      rw [succ_eq t]
      exact (mem_succ _ _).mpr (.inl ((mem_succ _ _).mpr (succ_before a n h.1 l)))
    refine ⟨_,_,u.1,sub_trans sub u.2.1,fun _ _ a b => u.2.1 _ (r _ _ a b),
      ?_,fun P t => ⟨w P t,fun _ _ a => (zero _ a).elim⟩⟩
    intro a b l _ t
    rw [succ_eq t]
    exact u.2.2.2 _ (r _ _ l (mem_succ _)) (succ_ne_zero _) (fun _ e => zero _ (edge_iff.mp e))
  rintro l _ ⟨q,m,r,sub,b,t,w⟩
  by_cases hl : l ∈ₘ n
  · obtain ⟨q',m',o,e⟩ := single h s hg hf v hl q m r (b _ _ hl (mem_succ _))
      (t _ _ hl (mem_irrefl _) (mem_succ _))
    refine ⟨_,_,o.1,sub_trans sub o.2.1,fun _ _ u v => o.2.1 _ (b _ _ u v),?_,?_⟩
    · intro a z ha l' c
      rw [succ_eq c]
      exact o.2.2.2 _ (b _ _ ha (mem_succ _))
        (fun eq => l' ((mem_succ _ _).mpr (.inr (succ_inj eq))))
        (t _ _ ha (fun i => l' ((mem_succ _ _).mpr (.inl i))) (mem_succ _))
    · intro P z
      obtain ⟨d',y⟩ := w _ (sub_trans o.2.2.1 z)
      refine ⟨d',?_⟩
      intro a ha l'
      rcases (mem_succ _ _).mp l' with k'|rfl
      · exact y _ ha k'
      · exact e P z
  refine ⟨_,_,r,sub,b,?_,?_⟩
  · intro a z ha k'
    exact t _ _ ha (fun e => k' ((mem_succ _ _).mpr (.inl e)))
  · intro P z
    refine ⟨(w _ z).1,?_⟩
    intro a ha l'
    rcases (mem_succ _ _).mp l' with k'|rfl
    · exact (w _ z).2 _ ha k'
    · exact (hl ha).elim

def Compiled (p P g d j k : M) :=
  Program P ∧ Spare p j k ∧ Transform d P ∅ₘ (num 1) ∅ₘ j k ∧
    ∀ a t i y z, CodeAt p a t i y z → Translation p P g j k a

theorem compile (h : Program p) (hg : Executable g) (hf : Executable f)
    (v : Inverse g f) (hd : Executable d) : ∃ P j k, Compiled p P g d j k := by
  obtain ⟨n,h⟩ := h
  obtain ⟨j,k,s⟩ := spare_exists (p:=p) (n:=n) h
  obtain ⟨_,_,r,_,_,_,u⟩ := progress_all h s hg hf v hd _ h.1
  obtain ⟨P,b,q⟩ := totalize r
  exact ⟨_,_,_,b,s,(u _ q).1,fun _ _ _ _ _ l =>
    (u _ q).2 _ (pc_valid h l) (pc_valid h l)⟩
end
end InvariantsUniversality.Internal884.Machine

/-! ## Sim -/

namespace InvariantsUniversality.Internal884.Machine
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {p q n m l a b d t f g r s i j k u v w x y z X Y c : M}

variable {P h : M}

def Mirrors (P X u j k c : M) :=
  ∃ a b r, IsOP a r c ∧ IsSucc a b ∧ At P X u b r ∧ edge r j ∅ₘ ∧ edge r k ∅ₘ

theorem mirror_start (l : Compiled p P g d j k) (hd : Bijection d ωₘ ωₘ)
    (o : IsOP ∅ₘ r c) (w : Init i r) (hr : Regs r) (t : edge d u i) (X : M) :
    Mirrors P X u j k c := by
  obtain ⟨s,e,a,b⟩ := init_regs (hd.1.val t).1
  have z := l.2.1
  have sj := b _ z.1.2.1 (Ne.symm z.1.2.2)
  have sk := b _ z.2.1.2.1 (Ne.symm z.2.1.2.2)
  obtain ⟨v,q,d'⟩ := l.2.2.1 _ _ t X u s (At.start e ⟨a,b⟩) a sj sk
  have e' : r = v := by
    apply graph_same hr q.info.2
    intro x y a'
    by_cases h : x = ∅ₘ
    · subst x
      rw [hr.2.2 _ _ _ a' w.1]
      exact d'.1
    · have l' := (hr.val a').1
      rw [hr.2.2 _ _ _ a' (w.2 _ l' h)]
      exact d'.2 _ _ h (b _ l' h)
  subst v
  exact ⟨_,_,_,o,mem_succ _,q,w.2 _ z.1.2.1 (Ne.symm z.1.2.2),
    w.2 _ z.2.1.2.1 (Ne.symm z.2.1.2.2)⟩

theorem mirror_step (l : Compiled p P g d j k) (hg : Bijection g ωₘ ωₘ)
    (pull : Pull g X Y) (a' : Mirrors P X u j k a)
    (v : Step p Y a b) (cb : Config b) : Mirrors P X u j k b := by
  obtain ⟨c,r,t,s,tag,i,y,z,w,cr,ts,o,q,alt⟩ := v
  obtain ⟨_,_,_,h,hb,t',xj,xk⟩ := a'
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp cr).symm.trans (op_spec.mp h))
  rw [succ_eq hb] at t'
  obtain ⟨_,_,ht,hs,ts'⟩ := cb
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp ts).symm.trans (op_spec.mp ts'))
  have tr := l.2.2.2 _ _ _ _ _ o _ _ _ _ _ _ _ o (mem_succ _) (mem_succ _) (mem_succ _)
  have sp := l.2.1.2.2.2 _ _ _ _ _ o
  have rest (a : M) (l' : Change r s i a) : edge s j ∅ₘ ∧ edge s k ∅ₘ :=
    ⟨l'.2 _ _ (Ne.symm sp.2.2) xj,l'.2 _ _ (Ne.symm sp.1.2.2) xk⟩
  refine ⟨_,_,_,ts,mem_succ _,?_⟩
  rcases tr with ⟨ne,k'⟩|⟨eq,k'⟩
  · rcases alt with ⟨g,rfl,_,v',ch⟩|⟨g,⟨g',rfl,rfl⟩|⟨rfl,_,v',ch⟩⟩|⟨g,_⟩
    · exact ⟨t'.step (next_nat ht) hs ⟨_,_,_,_,_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,
        k',q,.inl ⟨g,rfl,_,v',ch⟩⟩,rest _ ch⟩
    · exact ⟨t'.step (next_nat ht) hs ⟨_,_,_,_,_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,
        k',q,.inr (.inl ⟨g,.inl ⟨g',rfl,rfl⟩⟩)⟩,xj,xk⟩
    · exact ⟨t'.step (next_nat ht) hs ⟨_,_,_,_,_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,
        k',q,.inr (.inl ⟨g,.inr ⟨rfl,_,v',ch⟩⟩)⟩,rest _ ch⟩
    · exact (ne g).elim
  · rcases alt with ⟨g,_⟩|⟨g,_⟩|⟨_,rfl,cond⟩
    · exact (num_ne (by decide : 2 < 4) (g.symm.trans eq)).elim
    · exact (num_ne (by decide : 3 < 4) (g.symm.trans eq)).elim
    · obtain ⟨w',q'⟩ := hg.1.2.1 _ (t'.info.2.val q).2
      refine ⟨k' _ _ _ _ _ _ t' q xj xk q' ?_,xj,xk⟩
      rw [hg.inj.read_pull pull q'] at cond
      exact cond.imp (fun a => ⟨a.1,congrArg succ a.2⟩) (fun a => ⟨a.1,congrArg succ a.2⟩)

end
end InvariantsUniversality.Internal884.Machine

/-! ## Run -/

namespace InvariantsUniversality.Internal884.Machine
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {p q n m l a b d t f g r s i j k u v w x y z X Y c : M}

variable {P : M}

set_option maxHeartbeats 4500000 in
theorem mirror_trace (l : Compiled p P g d j k) (hg : Bijection g ωₘ ωₘ)
    (hd : Bijection d ωₘ ωₘ) (pull : Pull g X Y) (t : edge d u i)
    (a : Trace p Y i f n) (q : edge f n c) : Mirrors P X u j k c := by
  have r : ∀ m, m ∈ₘ ωₘ → m ∈ₘ succ n → ∀ x, edge f m x → Mirrors P X u j k x := by
    refine omega_induction (fun m => m ∈ₘ succ n → ∀ x, edge f m x → Mirrors P X u j k x)
      (by iu884_formula) ?_ ?_
    · intro _ x hx
      obtain ⟨v,s,y,b,w⟩ := a.2.2.1
      obtain ⟨_,_,_,hs,o⟩ := (Graph.typed a.graph y).2
      obtain ⟨_,rfl⟩ := op_inj ((op_spec.mp b).symm.trans (op_spec.mp o))
      rw [a.graph.2.2 _ _ _ hx y]
      exact mirror_start l hd b w hs t X
    intro m hm ih mn y hy
    have h : m ∈ₘ n := by
      rcases (mem_succ _ _).mp mn with h|h
      · exact nat_trans _ a.1 _ h _ (successor_mem _)
      · exact h ▸ successor_mem m
    have h' : m ∈ₘ succ n := (mem_succ _ _).mpr (.inl h)
    obtain ⟨x,hx⟩ := a.graph.2.1 _ h'
    exact mirror_step l hg pull (ih h' _ hx) (a.2.2.2 _ _ _ _ h (mem_succ _) hx hy)
      (Graph.typed a.graph hy).2
  exact r _ a.1 (successor_mem _) _ q

theorem run_translation (l : Compiled p P g d j k) (hg : Bijection g ωₘ ωₘ)
    (hd : Bijection d ωₘ ωₘ) (pull : Pull g X Y) (t : edge d u i)
    (hb : b ≠ num 4) (r : Runs p Y i b) : Runs P X u b := by
  obtain ⟨n,z,f,hn,o,q,h,m,c,a,s,j',y,w,e,v,l'⟩ := r
  have tr : Trace p Y i f n := ⟨hn,⟨_,o,q⟩,h,m⟩
  obtain ⟨_,_,_,k',p',f',_,_⟩ := mirror_trace l hg hd pull t tr e
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp v).symm.trans (op_spec.mp k'))
  have b' := l.2.2.2 _ _ _ _ _ l' _ _ _ _ _ _ _ l' p' (mem_succ _) (mem_succ _)
  rcases b' with ⟨_,b'⟩|⟨k,_⟩
  · exact f'.finish b'
  · exact (hb k).elim

/-- Simultaneous input and oracle translation on actual traces. The
program P is chosen before any input index or halting run. -/
theorem translates (h : Program p) (hg : Bijection g ωₘ ωₘ) (hd : Bijection d ωₘ ωₘ)
    (a : Executable g) (b : Executable f) (e : Inverse g f) (z : Executable d) :
    ∃ P, Program P ∧ ∀ X Y u i t, Pull g X Y → edge d u i →
      t ≠ num 4 → Runs p Y i t → Runs P X u t := by
  obtain ⟨P,_,_,w⟩ := compile h a b e z
  exact ⟨_,w.1,fun _ _ _ _ _ q v => run_translation w hg hd q v⟩

theorem computes_translate {U V : M} (hg : Bijection g ωₘ ωₘ) (hd : Bijection d ωₘ ωₘ)
    (a : Executable g) (b : Executable f) (e : Inverse g f) (z : Executable d)
    (l : Pull g X Y) (v : Pull d U V) (h : Computes Y U) : Computes X V := by
  obtain ⟨p,t,q⟩ := h
  obtain ⟨P,o,w⟩ := translates t hg hd a b e z
  refine ⟨_,o,?_⟩
  intro i hi
  obtain ⟨j,k⟩ := hd.1.2.1 _ hi
  rw [hd.inj.read_pull v k]
  rcases q _ (hd.1.val k).2 with ⟨u,t⟩|⟨u,t⟩
  · exact .inl ⟨u,w _ _ _ _ _ l k (num_ne (by decide : 1 < 4)) t⟩
  · exact .inr ⟨u,w _ _ _ _ _ l k (num_ne (by decide : 0 < 4)) t⟩
end
end InvariantsUniversality.Internal884.Machine

/-! ## Preserve -/

namespace InvariantsUniversality.Internal884.Machine
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {p q n m l a b d t f g r s i j k u v w x y z X Y c : M}


theorem neutral (M : Type u) [lang.Structure M] [ZF M] :
    ∃ g : M, Bijection g ωₘ ωₘ ∧ Inverse g g ∧ Executable g ∧ ∀ Z, Tape Z → Pull g Z Z := by
  obtain ⟨f,h,k⟩ := graph_of (a:=(ωₘ : M)) (b:=ωₘ) (fun x y => x = y)
    (by iu884_formula) (fun x hx => ⟨x,hx,rfl⟩) (fun _ _ _ _ h e => h.symm.trans e)
  have idf (x : M) (hx : x ∈ₘ ωₘ) := (k x x).mpr ⟨hx,rfl⟩
  refine ⟨f,⟨h,fun _ _ _ e t => ((k _ _).mp e).2.trans ((k _ _).mp t).2.symm,
    fun z hz => ⟨z,idf z hz⟩⟩,?_,?_,?_⟩
  · intro x y
    rw [k,k]
    constructor <;> rintro ⟨a,rfl⟩ <;> exact ⟨a,rfl⟩
  · intro i j s e a b ha hb
    apply (comp_id e.1 _ _ ha hb).map
    intro P t x y v
    obtain ⟨u,rfl⟩ := (k _ _).mp v
    exact (t ⟨x,u⟩).calc _
  · intro Z hz x
    refine ⟨fun t => ⟨_,idf _ (hz _ t),t⟩,?_⟩
    rintro ⟨_,e,l⟩
    obtain rfl := ((k _ _).mp e).2
    exact l

theorem pull_back (hg : Bijection g ωₘ ωₘ) (inv : Inverse g f)
    (hx : Tape X) (a : Pull g X Y) : Pull f Y X := by
  have b := hg.forward hx a
  intro i
  rw [b]
  exact exists_congr fun j => (and_comm.trans (and_congr_left fun _ => (inv _ _).symm))

/-- Two whole-program translations in each direction. The input of the
computation and its oracle are translated independently. -/
theorem degree_transport {d : Letter} (h : QueryGraph g d) (hx : Tape X) (_hy : Tape Y)
    (l : Pull g X Y) (Z : M) (hz : Tape Z) :
    (Computes X Z ∧ Computes Z X) ↔ (Computes Y Z ∧ Computes Z Y) := by
  obtain ⟨q,m,e,b,r⟩ := neutral M
  obtain ⟨f,k,v⟩ := h.1.inv
  have a := query_exec h
  have u := inverse_exec h v
  have w := pull_back h.1 v hx l
  have e' : Inverse f g := fun _ _ => (v _ _).symm
  have n := r _ hz
  exact ⟨fun p => ⟨computes_translate k m u a e' b w n p.1,
        computes_translate m h.1 b b e a n l p.2⟩,
    fun p => ⟨computes_translate h.1 m a u v b l n p.1,
        computes_translate m k b b e u n w p.2⟩⟩

theorem preserves {I R : M} (hf : Bijection f (prod I ωₘ) ωₘ) (ha : TapeList I a)
    (c : Columns f p R) : PreservesDegrees I a f R := by
  intro z w x y t l r i hi u v b d
  obtain ⟨_,_,_,_,g,s,k,o,j,h⟩ := labeled_pull hf ha c t l r hi b d
  apply ZF.ext
  intro Z
  rw [j,h]
  exact and_congr_right fun hz => degree_transport g s k o Z hz

theorem degree_preserving_columns {I : M} (ha : TapeList I a)
    (hf : Bijection f (prod I ωₘ) ωₘ) :
    ∃ p R, Columns f p R ∧ PreservesDegrees I a f R := by
  obtain ⟨_,_,t⟩ := columns_exist hf
  exact ⟨_,_,t,preserves hf ha t⟩
end
end InvariantsUniversality.Internal884.Machine

/-! ## Parity -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z v : M}

def Toggle (i S T : M) := ∀ j, j ∈ₘ T ↔ ¬(j ∈ₘ S ↔ j = i)
def BitTrace (n S x v : M) := ¬∅ₘ ∈ₘ v ∧
  ∀ i j, i ∈ₘ n → IsSucc i j → (j ∈ₘ v ↔ ¬(i ∈ₘ v ↔ i ∈ₘ S ∧ i ∈ₘ x))
def Minus (n S x : M) := ∃ v, BitTrace n S x v ∧ n ∈ₘ v

theorem trace_bits (S x : M) : ∀ n, n ∈ₘ ωₘ → ∃ v, BitTrace n S x v ∧ Sub v (succ n) := by
  suffices t : ∀ n, n ∈ₘ ωₘ → ∃ v, BitTrace n S x v ∧ ∀ i, i ∈ₘ v → i ∈ₘ n ∨ i = n from
    fun n hn => by
      obtain ⟨v,e,w⟩ := t n hn
      exact ⟨_,e,fun _ l => (mem_succ _ _).mpr (w _ l)⟩
  refine omega_induction (fun n => ∃ v, BitTrace n S x v ∧ ∀ i, i ∈ₘ v → i ∈ₘ n ∨ i = n)
    (by iu884_formula) ⟨∅ₘ,⟨zero _,fun _ _ l => (zero _ l).elim⟩,fun _ l => (zero _ l).elim⟩ ?_
  rintro n hn ⟨v,⟨v0,u⟩,w⟩
  obtain ⟨q,l⟩ := separation (succ (succ n)) (fun j =>
    j ∈ₘ v ∨ (j = succ n ∧ ¬(n ∈ₘ v ↔ n ∈ₘ S ∧ n ∈ₘ x))) (by iu884_formula)
  have agree (i : M) (hi : i ∈ₘ succ n) : i ∈ₘ q ↔ i ∈ₘ v := by
    have ne : i ≠ succ n := fun e => mem_irrefl _ (e ▸ hi)
    rw [l,and_iff_right ((mem_succ _ _).mpr (.inl hi))]
    exact or_iff_left (fun k => ne k.1)
  have zn : ∅ₘ ∈ₘ succ n := by
    rcases nat_top _ (next_nat hn) _ (successor_mem n) with k|k
    · exact (mem_succ _ _).mpr (.inr k.symm)
    · exact (mem_succ _ _).mpr (.inl k)
  refine ⟨q,⟨fun t => v0 ((agree _ zn).mp t),?_⟩,
    fun i e => (mem_succ _ _).mp ((l _).mp e).1⟩
  intro i j hi hj
  rw [agree _ hi,succ_eq hj]
  rcases (mem_succ _ _).mp hi with b|rfl
  · rw [agree _ ((mem_succ _ _).mpr (succ_before i n hn b))]
    exact u _ _ b (mem_succ _)
  · have ne : ¬succ i ∈ₘ v := fun t => mem_irrefl _ ((mem_succ _ _).mpr (w _ t))
    rw [l,and_iff_right (successor_mem _),or_iff_right ne,and_iff_right rfl]

theorem trace_agree (hn : n ∈ₘ ωₘ) (u : BitTrace n S x a) (v : BitTrace n S x b) :
    n ∈ₘ a ↔ n ∈ₘ b := by
  have h : ∀ i, i ∈ₘ ωₘ → i ∈ₘ succ n → (i ∈ₘ a ↔ i ∈ₘ b) := by
    refine omega_induction (fun i => i ∈ₘ succ n → (i ∈ₘ a ↔ i ∈ₘ b))
      (by iu884_formula) (fun _ => iff_of_false u.1 v.1) ?_
    intro i _ ih hi
    have l : i ∈ₘ n := by
      rcases (mem_succ _ _).mp hi with k|k
      · exact nat_trans _ hn _ k _ (successor_mem _)
      · exact k ▸ successor_mem _
    rw [u.2 _ _ l (mem_succ _),v.2 _ _ l (mem_succ _),
      ih ((mem_succ _ _).mpr (.inl l))]
  exact h n hn (successor_mem _)

theorem sign_read (hn : n ∈ₘ ωₘ) (w : BitTrace n S x v) : Minus n S x ↔ n ∈ₘ v := by
  refine ⟨?_,fun t => ⟨_,w,t⟩⟩
  rintro ⟨_,b,k⟩
  exact (trace_agree hn b w).mp k

theorem sign_zero (S x : M) : ¬Minus ∅ₘ S x := by
  rintro ⟨_,a,b⟩
  exact a.1 b

theorem sign_step (hn : n ∈ₘ ωₘ) (S x : M) :
    Minus (succ n) S x ↔ ¬(Minus n S x ↔ n ∈ₘ S ∧ n ∈ₘ x) := by
  obtain ⟨v,k,_⟩ := trace_bits S x _ (next_nat hn)
  have r : BitTrace n S x v := ⟨k.1,fun i j l => k.2 _ _ ((mem_succ _ _).mpr (.inl l))⟩
  rw [sign_read (next_nat hn) k,sign_read hn r,k.2 _ _ (successor_mem _) (mem_succ _)]

theorem symmetric : Minus n S x ↔ Minus n x S := by
  have q (S x : M) (m : Minus n S x) : Minus n x S := by
    obtain ⟨v,⟨a,b⟩,c⟩ := m
    refine ⟨v,⟨a,?_⟩,c⟩
    intro i j t l
    rw [b i j t l,show (i ∈ₘ S ∧ i ∈ₘ x) ↔ (i ∈ₘ x ∧ i ∈ₘ S) from and_comm]
  exact ⟨q _ _,q _ _⟩

theorem toggle_sign (t : Toggle i S T) (x : M) : ∀ n, n ∈ₘ ωₘ →
    ((Minus n S x ↔ Minus n T x) ↔ ¬(i ∈ₘ n ∧ i ∈ₘ x)) := by
  refine omega_induction (fun n => ((Minus n S x ↔ Minus n T x) ↔ ¬(i ∈ₘ n ∧ i ∈ₘ x)))
    (by iu884_formula) ?_ ?_
  · exact iff_of_true (iff_of_false (sign_zero _ _) (sign_zero _ _)) (fun l => zero i l.1)
  intro n hn ih
  rw [sign_step hn,sign_step hn,mem_succ,t]
  by_cases e : n = i
  · subst n
    have v := mem_irrefl i
    have z := ih.mpr (fun b => v b.1)
    rw [z]
    simp only [v,iff_true,true_and,or_true]
    tauto
  · have v : i ≠ n := Ne.symm e
    simp only [e,v,iff_false,not_not,or_false]
    tauto
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Ortho -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s : M}

def First (x y i : M) := ¬(i ∈ₘ x ↔ i ∈ₘ y) ∧ ∀ j, j ∈ₘ i → (j ∈ₘ x ↔ j ∈ₘ y)
def Twins (n x y S : M) := (Minus n S x ↔ Minus n S y)

theorem first_exists (hx : Sub x n) (hy : Sub y n) (d : x ≠ y) :
    ∃ i, i ∈ₘ n ∧ First x y i := by
  obtain ⟨A,t⟩ := separation n (fun i => ¬(i ∈ₘ x ↔ i ∈ₘ y)) (by iu884_formula)
  have ne : A ≠ ∅ₘ := by
    intro e
    apply d
    apply ZF.ext
    intro i
    by_cases h : i ∈ₘ n
    · exact Classical.byContradiction fun q => zero _ (e ▸ ((t _).mpr ⟨h,q⟩))
    · exact iff_of_false (fun b => h (hx _ b)) (fun b => h (hy _ b))
  obtain ⟨i,v,l⟩ := foundation _ ne
  obtain ⟨u,w⟩ := (t _).mp v
  refine ⟨_,u,w,?_⟩
  intro j hj
  by_cases b : j ∈ₘ n
  · exact Classical.byContradiction fun q => l _ hj ((t _).mpr ⟨b,q⟩)
  · exact iff_of_false (fun q => b (hx _ q)) (fun q => b (hy _ q))

theorem first_unique (hi : i ∈ₘ ωₘ) (hj : j ∈ₘ ωₘ) (l : First x y i) (k : First x y j) :
    i = j := by
  rcases nat_compare _ hi _ hj with b|b|b
  · exact (l.1 (k.2 _ b)).elim
  · exact b
  · exact (k.1 (l.2 _ b)).elim

theorem toggle_exists (hi : i ∈ₘ n) (s : Sub S n) :
    ∃ T, Sub T n ∧ Toggle i S T := by
  obtain ⟨T,t⟩ := separation n (fun j => ¬(j ∈ₘ S ↔ j = i)) (by iu884_formula)
  refine ⟨_,fun _ e => ((t _).mp e).1,fun j => (t j).trans (and_iff_right_of_imp ?_)⟩
  intro w
  exact Classical.byContradiction fun k => w (iff_of_false (fun e => k (s _ e))
    (fun e => k (e.symm ▸ hi)))

omit [ZF M] in
theorem reverse_toggle (t : Toggle i S T) : Toggle i T S := by
  intro j
  rw [t]
  tauto

theorem toggle_unique (t : Toggle i S T) (w : Toggle i S U) : T = U :=
  ZF.ext fun _ => (t _).trans (w _).symm

theorem flip_pair (hn : n ∈ₘ ωₘ) (hi : i ∈ₘ n) (l : First x y i)
    (t : Toggle i S T) : Twins n x y T ↔ ¬ Twins n x y S := by
  have a := toggle_sign t x n hn
  have b := toggle_sign t y n hn
  have c := l.1
  simp only [hi,true_and] at a b
  unfold Twins
  tauto

def Opposite (n x y S T : M) := ∃ i, i ∈ₘ n ∧ First x y i ∧ Toggle i S T

omit [ZF M] in
theorem opp_rev (h : Opposite n x y S T) : Opposite n x y T S := by
  obtain ⟨_,a,b,c⟩ := h
  exact ⟨_,a,b,reverse_toggle c⟩

theorem opp_unique (hn : n ∈ₘ ωₘ) (h : Opposite n x y S T) (k : Opposite n x y S U) :
    T = U := by
  obtain ⟨_,a,b,c⟩ := h
  obtain ⟨_,d,e,f⟩ := k
  obtain rfl := first_unique (nat_sub _ hn _ a) (nat_sub _ hn _ d) b e
  exact toggle_unique c f

theorem opp_exists (hx : Sub x n) (hy : Sub y n) (d : x ≠ y) (s : Sub S n) :
    ∃ T, Sub T n ∧ Opposite n x y S T := by
  obtain ⟨i,l,u⟩ := first_exists hx hy d
  obtain ⟨_,a,b⟩ := toggle_exists l s
  exact ⟨_,a,_,l,u,b⟩

theorem opp_sign (hn : n ∈ₘ ωₘ) (h : Opposite n x y S T) :
    Twins n x y T ↔ ¬Twins n x y S := by
  obtain ⟨_,a,b,c⟩ := h
  exact flip_pair hn a b c

/-- Exact orthogonality. Off the diagonal the positive and negative
contributions over all internal supports are in internal bijection. -/
theorem orthogonal (hn : n ∈ₘ ωₘ) (hx : Sub x n) (hy : Sub y n) (d : x ≠ y) :
    ∃ P N g, (∀ S, S ∈ₘ P ↔ Sub S n ∧ Twins n x y S) ∧
      (∀ S, S ∈ₘ N ↔ Sub S n ∧ ¬Twins n x y S) ∧ Bijection g P N := by
  obtain ⟨P,p⟩ := separation (power n) (Twins n x y) (by iu884_formula)
  obtain ⟨N,q⟩ := separation (power n) (fun S => ¬Twins n x y S) (by iu884_formula)
  simp only [power_spec] at p q
  have t (S : M) (l : S ∈ₘ P) : ∃ T, T ∈ₘ N ∧ Opposite n x y S T := by
    obtain ⟨s,a⟩ := (p _).mp l
    obtain ⟨T,u,h⟩ := opp_exists hx hy d s
    exact ⟨T,(q _).mpr ⟨u,fun b => (opp_sign hn h).mp b a⟩,h⟩
  obtain ⟨g,v,e⟩ := graph_of (Opposite n x y) (by iu884_formula) t
    (fun _ _ _ _ => opp_unique hn)
  refine ⟨_,_,_,p,q,v,fun _ _ _ a b =>
    opp_unique hn (opp_rev ((e _ _).mp a).2) (opp_rev ((e _ _).mp b).2),?_⟩
  intro T l
  obtain ⟨u,a⟩ := (q _).mp l
  obtain ⟨S,v,k⟩ := opp_exists hx hy d u
  exact ⟨_,(e _ _).mpr ⟨(p _).mpr ⟨v,(opp_sign hn k).mpr a⟩,opp_rev k⟩⟩
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Parseval -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D E L W S T U V X Y P N a b c d e f g h x y z r s : M}

/- A term t in V contributes +1 on C and -1 elsewhere to
the two-key kernel (f t, g t). Summation over V encodes arbitrary
signed multiplicities. No enumeration of V is used. -/
def Diag (f g t : M) := ∃ x, edge f t x ∧ edge g t x
def Agrees (n f g C S t : M) := ∃ x y, edge f t x ∧ edge g t y ∧
  (Twins n x y S ↔ t ∈ₘ C)
def Expanded (n f g C z : M) := ∃ S t, IsOP S t z ∧ Agrees n f g C S t
def Expansion (n V f g C P N : M) :=
  (∀ z, z ∈ₘ P ↔ z ∈ₘ prod (power n) V ∧ Expanded n f g C z) ∧
  (∀ z, z ∈ₘ N ↔ z ∈ₘ prod (power n) V ∧ ¬Expanded n f g C z)
def Diagonals (V f g C D E : M) :=
  (∀ t, t ∈ₘ D ↔ t ∈ₘ V ∧ Diag f g t ∧ t ∈ₘ C) ∧
  (∀ t, t ∈ₘ E ↔ t ∈ₘ V ∧ Diag f g t ∧ ¬t ∈ₘ C)
def Off (f g z : M) := ∃ S t, IsOP S t z ∧ ¬Diag f g t
def Couple (n f g z w : M) :=
  ∃ S T t x y, IsOP S t z ∧ IsOP T t w ∧ edge f t x ∧ edge g t y ∧ Opposite n x y S T

theorem expansion_exists (n V f g C : M) : ∃ P N, Expansion n V f g C P N := by
  obtain ⟨_,a⟩ := separation (prod (power n) V) (Expanded n f g C) (by iu884_formula)
  obtain ⟨_,b⟩ := separation (prod (power n) V) (fun z => ¬Expanded n f g C z)
    (by iu884_formula)
  exact ⟨_,_,a,b⟩

theorem diagonals_exist (V f g C : M) : ∃ D E, Diagonals V f g C D E := by
  obtain ⟨_,a⟩ := separation V (fun t => Diag f g t ∧ t ∈ₘ C) (by iu884_formula)
  obtain ⟨_,b⟩ := separation V (fun t => Diag f g t ∧ ¬ t ∈ₘ C) (by iu884_formula)
  exact ⟨_,_,a,b⟩

theorem expanded_iff (hf : Functional f) (hg : Functional g) (l : edge f a x) (k : edge g a y) :
    Expanded n f g C (op S a) ↔ (Twins n x y S ↔ a ∈ₘ C) := by
  constructor
  · rintro ⟨_,_,d,_,_,p,q,w⟩
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp d)
    obtain rfl := hf _ _ _ l p
    obtain rfl := hg _ _ _ k q
    exact w
  · exact fun w => ⟨_,_,op_spec.mpr rfl,_,_,l,k,w⟩

theorem off_iff : Off f g (op S a) ↔ ¬Diag f g a := by
  refine ⟨?_,fun d => ⟨_,_,op_spec.mpr rfl,d⟩⟩
  rintro ⟨_,_,u,q⟩
  obtain ⟨_,rfl⟩ := op_inj (op_spec.mp u)
  exact q

theorem diag_expanded (hf : Functional f) (hg : Functional g) (d : Diag f g a) :
    Expanded n f g C (op S a) ↔ a ∈ₘ C := by
  obtain ⟨x,l,k⟩ := d
  rw [expanded_iff hf hg l k]
  exact ⟨fun b => b.mp Iff.rfl,fun b => iff_of_true Iff.rfl b⟩

omit [ZF M] in
theorem reverse_couple (c : Couple n f g x y) : Couple n f g y x := by
  obtain ⟨_,_,_,_,_,l,k,p,q,o⟩ := c
  exact ⟨_,_,_,_,_,k,l,p,q,opp_rev o⟩

theorem couple_unique (hn : n ∈ₘ ωₘ) (hf : Functional f) (hg : Functional g)
    (c : Couple n f g x y) (v : Couple n f g x z) : y = z := by
  obtain ⟨_,_,_,_,_,l,k,p,q,o⟩ := c
  obtain ⟨_,_,_,_,_,d,e,h,r,s⟩ := v
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp l).symm.trans (op_spec.mp d))
  obtain rfl := hf _ _ _ p h
  obtain rfl := hg _ _ _ q r
  obtain rfl := opp_unique hn o s
  exact (op_spec.mp k).trans (op_spec.mp e).symm

theorem pair_off (hn : n ∈ₘ ωₘ) (hf : MapOn f V (power n)) (hg : MapOn g V (power n))
    (C : M) (h : z ∈ₘ prod (power n) V) (l : Off f g z) :
    ∃ w, w ∈ₘ prod (power n) V ∧ Off f g w ∧ Couple n f g z w ∧
      (Expanded n f g C w ↔ ¬Expanded n f g C z) := by
  obtain ⟨S,t,hS,ht,rfl⟩ := prod_elim h
  obtain ⟨x,p⟩ := hf.2.1 _ ht
  obtain ⟨y,q⟩ := hg.2.1 _ ht
  have ne : x ≠ y := by
    rintro rfl
    exact off_iff.mp l ⟨_,p,q⟩
  obtain ⟨T,k,b⟩ := opp_exists (power_spec.mp (hf.val p).2) (power_spec.mp (hg.val q).2)
    ne (power_spec.mp hS)
  refine ⟨op T t,op_mem.mpr ⟨power_spec.mpr k,ht⟩,off_iff.mpr (off_iff.mp l),
    ⟨_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,p,q,b⟩,?_⟩
  rw [expanded_iff hf.2.2 hg.2.2 p q,expanded_iff hf.2.2 hg.2.2 p q,opp_sign hn b]
  tauto

def DisjointSum (P A B : M) := Cup A B P ∧ ∀ z, z ∈ₘ A → ¬z ∈ₘ B

/-- Exact signed Parseval in cancellation form. After deleting two
equally numerous internal sets L and R of off-diagonal terms, the two
residual sets are literally Ω × D and Ω × E. -/
theorem parseval (hn : n ∈ₘ ωₘ) (hf : MapOn f V (power n)) (hg : MapOn g V (power n))
    (u : Expansion n V f g C P N) (v : Diagonals V f g C D U) :
    ∃ L R h, DisjointSum P L (prod (power n) D) ∧
      DisjointSum N R (prod (power n) U) ∧ Bijection h L R := by
  obtain ⟨L,l⟩ := separation P (Off f g) (by iu884_formula)
  obtain ⟨R,r⟩ := separation N (Off f g) (by iu884_formula)
  have t (x : M) (hx : x ∈ₘ L) : ∃ y, y ∈ₘ R ∧ Couple n f g x y := by
    obtain ⟨e,k⟩ := (l _).mp hx
    obtain ⟨a,b⟩ := (u.1 _).mp e
    obtain ⟨y,q,d,m,w⟩ := pair_off hn hf hg C a k
    exact ⟨_,(r _).mpr ⟨(u.2 _).mpr ⟨q,fun z => w.mp z b⟩,d⟩,m⟩
  obtain ⟨h,b,e⟩ := graph_of (Couple n f g) (by iu884_formula) t
    (fun _ _ _ _ => couple_unique hn hf.2.2 hg.2.2)
  have pos (z : M) : z ∈ₘ prod (power n) D ↔ z ∈ₘ P ∧ ¬Off f g z := by
    constructor
    · intro p
      obtain ⟨S,i,a,c,rfl⟩ := prod_elim p
      obtain ⟨i',d',m⟩ := (v.1 _).mp c
      exact ⟨(u.1 _).mpr ⟨op_mem.mpr ⟨a,i'⟩,(diag_expanded hf.2.2 hg.2.2 d').mpr m⟩,
        fun z => off_iff.mp z d'⟩
    · rintro ⟨w,o⟩
      obtain ⟨p,z'⟩ := (u.1 _).mp w
      obtain ⟨S,i,a,c,rfl⟩ := prod_elim p
      have d' : Diag f g i := Classical.byContradiction fun r => o (off_iff.mpr r)
      exact op_mem.mpr ⟨a,(v.1 _).mpr ⟨c,d',(diag_expanded hf.2.2 hg.2.2 d').mp z'⟩⟩
  have neg (z : M) : z ∈ₘ prod (power n) U ↔ z ∈ₘ N ∧ ¬Off f g z := by
    constructor
    · intro p
      obtain ⟨S,i,a,c,rfl⟩ := prod_elim p
      obtain ⟨i',d',m⟩ := (v.2 _).mp c
      exact ⟨(u.2 _).mpr ⟨op_mem.mpr ⟨a,i'⟩,fun z => m ((diag_expanded hf.2.2 hg.2.2 d').mp z)⟩,
        fun z => off_iff.mp z d'⟩
    · rintro ⟨w,o⟩
      obtain ⟨p,z'⟩ := (u.2 _).mp w
      obtain ⟨S,i,a,c,rfl⟩ := prod_elim p
      have d' : Diag f g i := Classical.byContradiction fun r => o (off_iff.mpr r)
      exact op_mem.mpr ⟨a,(v.2 _).mpr ⟨c,d',fun z => z' ((diag_expanded hf.2.2 hg.2.2 d').mpr z)⟩⟩
  refine ⟨L,R,h,⟨?_,fun z a c => ((pos z).mp c).2 ((l z).mp a).2⟩,
    ⟨?_,fun z a c => ((neg z).mp c).2 ((r z).mp a).2⟩,b,?_,?_⟩
  · intro z
    rw [l,pos]
    tauto
  · intro z
    rw [r,neg]
    tauto
  · exact fun _ _ _ p q => couple_unique hn hf.2.2 hg.2.2
      (reverse_couple ((e _ _).mp p).2) (reverse_couple ((e _ _).mp q).2)
  · intro y hy
    obtain ⟨p,q⟩ := (r _).mp hy
    obtain ⟨a,d⟩ := (u.2 _).mp p
    obtain ⟨z,z',o,j,m⟩ := pair_off hn hf hg C a q
    exact ⟨_,(e _ _).mpr ⟨(l _).mpr ⟨(u.1 _).mpr ⟨z',m.mpr d⟩,o⟩,reverse_couple j⟩⟩
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Frame -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G : M}

/-- Break the shared input x in the word table into two independent
inputs x,t. The diagonal t=x will recover the original frame. -/
def Wide (f b x t y z u v : M) := ∃ o j k a c q r s, IsOP t o b ∧ IsOP j k a ∧
  IsOP y z c ∧ IsOP x c q ∧ IsOP a q o ∧ IsOP j x r ∧ IsOP k t s ∧ edge f r u ∧ edge f s v

theorem wide_unique {x' t' y' z' u' v' : M} (h : Functional f)
    (l : Wide f b x t y z u v) (r : Wide f b x' t' y' z' u' v') :
    x = x' ∧ t = t' ∧ y = y' ∧ z = z' ∧ u = u' ∧ v = v' := by
  obtain ⟨_,_,_,_,_,_,_,_,a,c,d,e,g,i,j,k,m⟩ := l
  obtain ⟨_,_,_,_,_,_,_,_,a',c',d',e',g',i',j',k',m'⟩ := r
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp a).symm.trans (op_spec.mp a'))
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp g).symm.trans (op_spec.mp g'))
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp c).symm.trans (op_spec.mp c'))
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp e).symm.trans (op_spec.mp e'))
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp d).symm.trans (op_spec.mp d'))
  obtain rfl := (op_spec.mp i).trans (op_spec.mp i').symm
  obtain rfl := (op_spec.mp j).trans (op_spec.mp j').symm
  exact ⟨rfl,rfl,rfl,rfl,h _ _ _ k k',h _ _ _ m m'⟩

theorem wide_frame : Wide f (op t o) x t y z u v ↔
    ∃ j k, o = op (op j k) (op x (op y z)) ∧ edge f (op j x) u ∧ edge f (op k t) v := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,a,c,d,e,g,i,j,k,m⟩
    obtain ⟨_,rfl⟩ := op_inj (op_spec.mp a)
    rw [op_spec.mp i] at k
    rw [op_spec.mp j] at m
    exact ⟨_,_,by rw [op_spec.mp g,op_spec.mp c,op_spec.mp e,op_spec.mp d],k,m⟩
  · rintro ⟨_,_,rfl,k,m⟩
    exact ⟨_,_,_,_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl,
      op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl,k,m⟩

theorem wide_diag : Wide f (op x o) x x y z u v ↔ Frame f o x y z u v := by
  constructor
  · rintro ⟨_,j,k,a,c,q,r,s,l,m⟩
    obtain ⟨_,rfl⟩ := op_inj (op_spec.mp l)
    exact ⟨j,k,a,c,q,r,s,m⟩
  · rintro ⟨j,k,a,c,q,r,s,m⟩
    exact ⟨_,j,k,a,c,q,r,s,op_spec.mpr rfl,m⟩

theorem wide_mem (d : b ∈ₘ prod W (Words J W)) (l : Wide f b x t y z u v) :
    x ∈ₘ W ∧ t ∈ₘ W ∧ ∃ o, b = op t o ∧ o ∈ₘ Words J W := by
  obtain ⟨o,_,_,_,_,_,_,_,a,_,_,c,e,_⟩ := l
  rw [op_spec.mp a,op_mem] at d
  refine ⟨?_,d.1,_,op_spec.mp a,d.2⟩
  have hm := d.2
  rw [op_spec.mp e,op_spec.mp c] at hm
  exact (op_mem.mp (op_mem.mp hm).2).1

theorem frame_mem (d : o ∈ₘ Words J W) (l : Frame f o x y z u v) : x ∈ₘ W := by
  obtain ⟨_,_,_,_,_,_,_,_,_,c,e,_⟩ := l
  rw [op_spec.mp e,op_spec.mp c] at d
  exact (op_mem.mp (op_mem.mp d).2).1

def Live (f A b : M) := ∃ x t y z u v, Wide f b x t y z u v ∧ Diff A u y ∧ Diff A v z
def Plus (f A b : M) := ∃ x t y z u v, Wide f b x t y z u v ∧ ¬Diff A u v
def LeftKey (f b x : M) := ∃ t y z u v, Wide f b x t y z u v
def RightKey (f b t : M) := ∃ x y z u v, Wide f b x t y z u v
def Keys (f J W A V C F G : M) :=
  (∀ b, b ∈ₘ V ↔ b ∈ₘ prod W (Words J W) ∧ Live f A b) ∧
  (∀ b, b ∈ₘ C ↔ b ∈ₘ V ∧ Plus f A b) ∧
  MapOn F V W ∧ MapOn G V W ∧
  (∀ b x, edge F b x ↔ b ∈ₘ V ∧ LeftKey f b x) ∧
  (∀ b t, edge G b t ↔ b ∈ₘ V ∧ RightKey f b t)

theorem keys_exist (h : Functional f) (J W A : M) : ∃ V C F G, Keys f J W A V C F G := by
  obtain ⟨V,l⟩ := separation (prod W (Words J W)) (Live f A) (by iu884_formula)
  obtain ⟨C,k⟩ := separation V (Plus f A) (by iu884_formula)
  have total (b : M) (hb : b ∈ₘ V) :
      (∃ x, x ∈ₘ W ∧ LeftKey f b x) ∧ (∃ t, t ∈ₘ W ∧ RightKey f b t) := by
    obtain ⟨d,_,_,_,_,_,_,a,_⟩ := (l _).mp hb
    have e := wide_mem d a
    exact ⟨⟨_,e.1,_,_,_,_,_,a⟩,⟨_,e.2.1,_,_,_,_,_,a⟩⟩
  have left (b : M) (_ : b ∈ₘ V) (x y : M) (u : LeftKey f b x) (v : LeftKey f b y) : x = y := by
    obtain ⟨_,_,_,_,_,a⟩ := u
    obtain ⟨_,_,_,_,_,d⟩ := v
    exact (wide_unique h a d).1
  have right (b : M) (_ : b ∈ₘ V) (x y : M) (u : RightKey f b x) (v : RightKey f b y) : x = y := by
    obtain ⟨_,_,_,_,_,a⟩ := u
    obtain ⟨_,_,_,_,_,d⟩ := v
    exact (wide_unique h a d).2.1
  obtain ⟨F,p,q⟩ := graph_of (LeftKey f) (by iu884_formula) (fun b hb => (total b hb).1) left
  obtain ⟨G,r,s⟩ := graph_of (RightKey f) (by iu884_formula) (fun b hb => (total b hb).2) right
  exact ⟨V,C,F,G,l,k,p,r,q,s⟩
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Diagonal -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G : M}

def Projects (f b o : M) := ∃ x y z u v, IsOP x o b ∧ Frame f o x y z u v

theorem proj_unique (l : Projects f b o) (r : Projects f b p) : o = p := by
  obtain ⟨_,_,_,_,_,a,_⟩ := l
  obtain ⟨_,_,_,_,_,d,_⟩ := r
  exact (op_inj ((op_spec.mp a).symm.trans (op_spec.mp d))).2

theorem proj_inj (h : Functional f) (l : Projects f a o) (r : Projects f b o) : a = b := by
  obtain ⟨_,_,_,_,_,k,t⟩ := l
  obtain ⟨_,_,_,_,_,d,w⟩ := r
  obtain rfl := (Frame.unique h t w).1
  exact (op_spec.mp k).trans (op_spec.mp d).symm

theorem project (h : Functional f) (l : ∀ b, b ∈ₘ D → ∃ o, o ∈ₘ P ∧ Projects f b o)
    (k : ∀ o, o ∈ₘ P → ∃ b, b ∈ₘ D ∧ Projects f b o) :
    ∃ r, Bijection r D P := by
  obtain ⟨r,v,e⟩ := graph_of (Projects f) (by iu884_formula) l (fun _ _ _ _ => proj_unique)
  refine ⟨r,v,fun _ _ _ a b => proj_inj h ((e _ _).mp a).2 ((e _ _).mp b).2,?_⟩
  intro o ho
  obtain ⟨_,a,b⟩ := k _ ho
  exact ⟨_,(e _ _).mpr ⟨a,b⟩⟩

theorem diag_word (h : Functional f) (k : Keys f J W A V C F G)
    (d : b ∈ₘ V) (t : Diag F G b) :
    ∃ o x y z u v, b = op x o ∧ o ∈ₘ Words J W ∧ Frame f o x y z u v ∧
      Diff A u y ∧ Diff A v z ∧ (b ∈ₘ C ↔ ¬Diff A u v) := by
  obtain ⟨e,x,w,y,z,u,v,a,p,q⟩ := (k.1 _).mp d
  obtain ⟨_,_,o,l,m⟩ := wide_mem e a
  obtain ⟨i,r,s⟩ := t
  obtain rfl := k.2.2.1.2.2 _ _ _ r ((k.2.2.2.2.1 _ _).mpr ⟨d,_,_,_,_,_,a⟩)
  obtain rfl := k.2.2.2.1.2.2 _ _ _ s ((k.2.2.2.2.2 _ _).mpr ⟨d,_,_,_,_,_,a⟩)
  subst b
  refine ⟨_,_,_,_,_,_,rfl,m,wide_diag.mp a,p,q,?_⟩
  rw [k.2.1,and_iff_right d]
  refine ⟨?_,fun e => ⟨_,_,_,_,_,_,a,e⟩⟩
  rintro ⟨_,_,_,_,_,_,b,e⟩
  obtain ⟨_,_,_,_,rfl,rfl⟩ := wide_unique h a b
  exact e

theorem word_diag (h : Functional f) (k : Keys f J W A V C F G)
    (d : o ∈ₘ Words J W) (a : Frame f o x y z u v) (p : Diff A u y) (q : Diff A v z) :
    op x o ∈ₘ V ∧ Diag F G (op x o) ∧ (op x o ∈ₘ C ↔ ¬Diff A u v) := by
  have w := wide_diag.mpr a
  have e := (k.1 _).mpr ⟨op_mem.mpr ⟨frame_mem d a,d⟩,_,_,_,_,_,_,w,p,q⟩
  refine ⟨e,⟨_,(k.2.2.2.2.1 _ _).mpr ⟨e,_,_,_,_,_,w⟩,
    (k.2.2.2.2.2 _ _).mpr ⟨e,_,_,_,_,_,w⟩⟩,?_⟩
  rw [k.2.1,and_iff_right e]
  refine ⟨?_,fun e => ⟨_,_,_,_,_,_,w,e⟩⟩
  rintro ⟨_,_,_,_,_,_,b,e⟩
  obtain ⟨_,_,_,_,rfl,rfl⟩ := wide_unique h w b
  exact e

theorem diag_bij (h : Functional f) (k : Keys f J W A V C F G)
    (d : Diagonals V F G C D E)
    (p : Table f J W (fun _ y z u v => Pos A y z u v) P)
    (q : Table f J W (fun _ y z u v => Neg A y z u v) N) :
    (∃ r, Bijection r D P) ∧ (∃ s, Bijection s E N) := by
  refine ⟨project h ?_ ?_,project h ?_ ?_⟩
  · intro b hb
    obtain ⟨l,t,i⟩ := (d.1 _).mp hb
    obtain ⟨o,_,_,_,_,_,rfl,e,w,a,c,m⟩ := diag_word h k l t
    exact ⟨o,(p _).mpr ⟨e,_,_,_,_,_,w,a,c,m.mp i⟩,_,_,_,_,_,op_spec.mpr rfl,w⟩
  · intro o ho
    obtain ⟨e,x,_,_,_,_,w,a,c,i⟩ := (p _).mp ho
    obtain ⟨l,t,m⟩ := word_diag h k e w a c
    exact ⟨op x o,(d.1 _).mpr ⟨l,t,m.mpr i⟩,_,_,_,_,_,op_spec.mpr rfl,w⟩
  · intro b hb
    obtain ⟨l,t,i⟩ := (d.2 _).mp hb
    obtain ⟨o,_,_,_,_,_,rfl,e,w,a,c,m⟩ := diag_word h k l t
    exact ⟨o,(q _).mpr ⟨e,_,_,_,_,_,w,a,c,Classical.byContradiction (fun z => i (m.mpr z))⟩,
      _,_,_,_,_,op_spec.mpr rfl,w⟩
  · intro o ho
    obtain ⟨e,x,_,_,_,_,w,a,c,i⟩ := (q _).mp ho
    obtain ⟨l,t,m⟩ := word_diag h k e w a c
    exact ⟨op x o,(d.2 _).mpr ⟨l,t,fun r => m.mp r i⟩,_,_,_,_,_,op_spec.mpr rfl,w⟩

def FourierTable (f J n A P N : M) :=
  ∃ V C F G X Y D E L R h r s, Keys f J (power n) A V C F G ∧
    Expansion n V F G C X Y ∧ Diagonals V F G C D E ∧
    DisjointSum X L (prod (power n) D) ∧ DisjointSum Y R (prod (power n) E) ∧
    Bijection h L R ∧ Bijection r D P ∧ Bijection s E N

theorem table_parseval (hn : n ∈ₘ ωₘ) (h : Functional f)
    (p : Table f J (power n) (fun _ y z u v => Pos A y z u v) P)
    (q : Table f J (power n) (fun _ y z u v => Neg A y z u v) N) :
    FourierTable f J n A P N := by
  obtain ⟨V,C,F,G,k⟩ := keys_exist h J (power n) A
  obtain ⟨X,Y,u⟩ := expansion_exists n V F G C
  obtain ⟨D,E,d⟩ := diagonals_exist V F G C
  obtain ⟨L,R,i,a,b,c⟩ := parseval hn k.2.2.1 k.2.2.2.1 u d
  obtain ⟨⟨r,v⟩,⟨s,w⟩⟩ := diag_bij h k d p q
  exact ⟨V,C,F,G,X,Y,D,E,L,R,i,r,s,k,u,d,a,b,c,v,w⟩
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Table -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G : M}

def Stationary (f J W : M) := MapOn f (prod J W) W ∧
  ∀ j x, j ∈ₘ J → x ∈ₘ W → edge f (op j x) x

theorem stationary_exists (J W : M) : ∃ f, Stationary f J W := by
  have t (b : M) (hb : b ∈ₘ prod J W) : ∃ x, x ∈ₘ W ∧ ∃ j, IsOP j x b := by
    obtain ⟨_,_,_,e,rfl⟩ := prod_elim hb
    exact ⟨_,e,_,op_spec.mpr rfl⟩
  obtain ⟨f,k,w⟩ := graph_of (fun b x => ∃ j, IsOP j x b) (by iu884_formula) t (by
    rintro _ _ _ _ ⟨_,l⟩ ⟨_,a⟩
    exact (op_inj ((op_spec.mp l).symm.trans (op_spec.mp a))).2)
  exact ⟨f,k,fun _ _ l a => (w _ _).mpr ⟨op_mem.mpr ⟨l,a⟩,_,op_spec.mpr rfl⟩⟩

theorem change_frame (d : o ∈ₘ Words J W) (a : Frame f o x y z u v)
    (k : MapOn g (prod J W) W) : ∃ i j, Frame g o x y z i j := by
  obtain ⟨b,c,r,s,t⟩ := wide_frame.mp (wide_diag.mpr a)
  rw [r] at d
  have e := op_mem.mp (op_mem.mp d).1
  have w := (op_mem.mp (op_mem.mp d).2).1
  obtain ⟨_,l⟩ := k.2.1 _ (op_mem.mpr ⟨e.1,w⟩)
  obtain ⟨_,m⟩ := k.2.1 _ (op_mem.mpr ⟨e.2,w⟩)
  exact ⟨_,_,wide_diag.mp (wide_frame.mpr ⟨_,_,r,l,m⟩)⟩

theorem fixed_frame (d : o ∈ₘ Words J W) (a : Frame f o x y z u v)
    (k : Stationary f J W) : u = x ∧ v = x := by
  obtain ⟨b,c,r,s,t⟩ := wide_frame.mp (wide_diag.mpr a)
  rw [r] at d
  have e := op_mem.mp (op_mem.mp d).1
  have w := (op_mem.mp (op_mem.mp d).2).1
  exact ⟨k.1.2.2 _ _ _ s (k.2 _ _ e.1 w),k.1.2.2 _ _ _ t (k.2 _ _ e.2 w)⟩

theorem centered_parseval (hn : n ∈ₘ ωₘ) (k : Stationary f J (power n))
    (a : MapOn g (prod J (power n)) (power n))
    (t : Table g J (power n) (fun x y z _ _ => Centered A x y z) T) :
    FourierTable f J n A T ∅ₘ := by
  apply table_parseval hn k.1.2.2
  · intro o
    rw [t]
    refine and_congr_right fun d => ?_
    constructor
    · rintro ⟨x,y,z,_,_,l,w⟩
      obtain ⟨i,j,r⟩ := change_frame d l k.1
      obtain ⟨rfl,rfl⟩ := fixed_frame d r k
      exact ⟨_,_,_,_,_,r,w.1,w.2,fun q => q Iff.rfl⟩
    · rintro ⟨x,y,z,_,_,l,w⟩
      obtain ⟨rfl,rfl⟩ := fixed_frame d l k
      obtain ⟨i,j,r⟩ := change_frame d l a
      exact ⟨_,_,_,_,_,r,w.1,w.2.1⟩
  · intro o
    refine iff_of_false (zero _) ?_
    rintro ⟨d,_,_,_,_,_,l,_,_,q⟩
    obtain ⟨rfl,rfl⟩ := fixed_frame d l k
    exact q Iff.rfl

/-- The two exact signed expansions, on the same sufficiently large
model-finite window with the original lookup and original moment sets. -/
theorem event_parseval (h : Moves p R) (hm : m ∈ₘ ωₘ) (D : M) :
    ∃ n g f A T P N B, n ∈ₘ ωₘ ∧ Covers p m n ∧ FiniteAction p n g ∧
      Stationary f (num 64) (power n) ∧
      (∀ x, x ∈ₘ A ↔ x ∈ₘ power n ∧ Cyl m D x) ∧
      Moments g (num 64) (power n) A T P N B ∧
      FourierTable f (num 64) n A T ∅ₘ ∧ FourierTable g (num 64) n A P N := by
  obtain ⟨n,g,A,T,P,N,B,hn,v,a,b,l,_⟩ := moment_window h hm D
  obtain ⟨f,k⟩ := stationary_exists (num 64) (power n)
  exact ⟨n,g,f,A,T,P,N,B,hn,v,a,k,b,l,centered_parseval hn k a.1 l.1,
    table_parseval hn a.1.2.2 l.2.1 l.2.2.1⟩
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Covariance -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G : M}

theorem trivial_sign (x : M) : ∀ n, n ∈ₘ ωₘ → ¬Minus n ∅ₘ x := by
  refine omega_induction (fun n => ¬Minus n ∅ₘ x) (by iu884_formula) (sign_zero _ _) ?_
  intro n hn ih
  rw [sign_step hn]
  exact not_not_intro (iff_of_false ih (fun e => zero n e.1))

omit [ZF M] in
theorem toggle_new (l : Adds S i T) (h : ¬ i ∈ₘ S) : Toggle i S T := by
  intro j
  rw [l]
  by_cases e : j = i
  · subst j
    simp only [h,iff_true,or_true,not_false_eq_true]
  · simp only [e,or_false,iff_false,not_not]

omit [ZF M] in
theorem image_add (b : Functional r) (e : edge r i j) (a : Adds S i T)
    (l : Image r S U) (k : Image r T V) : Adds U j V := by
  intro y
  rw [k,l]
  constructor
  · rintro ⟨d,t,v⟩
    rcases (a _).mp t with w|rfl
    · exact .inl ⟨_,w,v⟩
    · exact .inr (b _ _ _ v e)
  · rintro (⟨_,w,v⟩|rfl)
    · exact ⟨_,(a _).mpr (.inl w),v⟩
    · exact ⟨_,(a _).mpr (.inr rfl),e⟩

theorem image_sign (hn : n ∈ₘ ωₘ) (b : Injection r a d) (base : Sub n a) (k : KFin S)
    (l : Sub S n) (c : ∀ i j, i ∈ₘ S → edge r i j → j ∈ₘ n)
    (a : Pull r x y) (e : Image r S T) : Minus n T x ↔ Minus n S (cap y n) := by
  suffices t : ∀ V, Image r S V → (Minus n V x ↔ Minus n S (cap y n)) from t _ e
  let q := cap y n
  refine kfin_ind k (fun U => ∀ V, Image r U V → (Minus n V x ↔ Minus n U q))
    (by iu884_formula) ?_ ?_
  · intro V w
    have h : V = ∅ₘ := no_empty fun _ d => by
      obtain ⟨_,f,_⟩ := (w _).mp d
      exact (zero _ f).elim
    rw [h]
    exact iff_of_false (trivial_sign _ _ hn) (trivial_sign _ _ hn)
  intro U i W h hi add ih V v
  by_cases z : i ∈ₘ U
  · have : W = U := ZF.ext fun j => (add j).trans (or_iff_left_of_imp fun t => t ▸ z)
    subst W
    exact ih _ v
  obtain ⟨j,m⟩ := b.1.2.1 i (base _ (l _ hi))
  obtain ⟨D,_,d⟩ := b.image (sub_trans h (sub_trans l base))
  have t := toggle_sign (toggle_new add z) q _ hn
  have w := toggle_sign (toggle_new (image_add b.1.2.2 m add d v)
    (fun r => z ((b.read_image d m).mp r))) x _ hn
  have r : i ∈ₘ q ↔ j ∈ₘ x := (mem_cap _ _ _).trans
    ((and_iff_left (l _ hi)).trans (b.read_pull a m))
  rw [r,and_iff_right (l _ hi)] at t
  rw [and_iff_right (c _ _ hi m),ih _ d] at w
  tauto

/-- A coefficient at S in the small window travels to its actual image
under r. This concerns the finite lookup, which need not permute the
larger window. -/
theorem travel_sign (h : Moves p R) (hm : m ∈ₘ ωₘ) (hn : n ∈ₘ ωₘ)
    (c : Covers p m n) (a : FiniteAction p n g) (l : Sub S m)
    (w : Travel p S j T) (f : edge g (op j x) y) :
    Sub T n ∧ (Minus n T x ↔ Minus n S y) := by
  obtain ⟨_,r,e,d⟩ := w
  have b := (Graph.typed (B:=fun r => Bijection r ωₘ ωₘ) h.1 e).2.inj
  have t (i u : M) (s : i ∈ₘ S) (p : edge r i u) := c.2 _ _ _ _ e (l _ s) p
  obtain ⟨z,_,v⟩ := b.pull x
  rw [a.1.2.2 _ _ _ f (a.2 _ _ _ _ e (op_mem.mp (a.1.val f).1).2 v)]
  refine ⟨?_,image_sign hn b (nat_sub _ hn) (k_subset (k_nat _ hm) l) (sub_trans l c.1) t v d⟩
  intro u hu
  obtain ⟨_,s,p⟩ := (d _).mp hu
  exact t _ _ s p
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Extend -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G : M}

def Selects (P : M → M → Prop) (S g : M) :=
  Functional g ∧ (∀ i v, edge g i v → i ∈ₘ S ∧ P i v) ∧ (∀ i, i ∈ₘ S → ∃ v, edge g i v)

theorem choose_finite (s : KFin S) (P : M → M → Prop)
    (h : FO (fun e : Unit → M => ∃ g, Selects P (e ()) g))
    (k : ∀ i, i ∈ₘ S → ∃ v, P i v) : ∃ g, Selects P S g := by
  refine kfin_ind s (fun A => ∃ g, Selects P A g) h ?_ ?_
  · have z (a b : M) (e : edge ∅ₘ a b) : False := zero _ (edge_iff.mp e)
    exact ⟨∅ₘ,fun _ _ _ t => (z _ _ t).elim,fun _ _ t => (z _ _ t).elim,
      fun _ l => (zero _ l).elim⟩
  rintro A i B _ hi t ⟨g,a,b,c⟩
  by_cases d : i ∈ₘ A
  · have w : B = A := ZF.ext fun j => (t j).trans (or_iff_left_of_imp fun e => e.symm ▸ d)
    exact w.symm ▸ (show ∃ g, Selects P A g from ⟨g,a,b,c⟩)
  obtain ⟨v,l⟩ := k i hi
  let r := insertM (op i v) g
  have e (x y : M) : edge r x y ↔ edge g x y ∨ x = i ∧ y = v := by
    rw [edge_iff,add_spec,edge_iff]
    exact or_congr Iff.rfl ⟨op_inj,by rintro ⟨rfl,rfl⟩;rfl⟩
  refine ⟨r,?_,?_,?_⟩
  · intro x y z p q
    rcases (e _ _).mp p with m|⟨rfl,rfl⟩ <;> rcases (e _ _).mp q with n|⟨u,rfl⟩
    · exact a _ _ _ m n
    · exact (d (u ▸ (b _ _ m).1)).elim
    · exact (d (b _ _ n).1).elim
    · rfl
  · intro x y p
    rcases (e _ _).mp p with m|⟨rfl,rfl⟩
    · exact ⟨(t _).mpr (.inl (b _ _ m).1),(b _ _ m).2⟩
    · exact ⟨(t _).mpr (.inr rfl),l⟩
  · intro x hx
    rcases (t _).mp hx with m|rfl
    · obtain ⟨_,q⟩ := c _ m
      exact ⟨_,(e _ _).mpr (.inl q)⟩
    · exact ⟨_,(e _ _).mpr (.inr ⟨rfl,rfl⟩)⟩

def Switch (a b x y : M) := (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x ≠ a ∧ x ≠ b ∧ x = y)

omit [ZF M] [lang.Structure M] in
theorem switch_uniq (u : Switch a b x y) (v : Switch a b x z) : y = z := by
  unfold Switch at *
  rcases u with ⟨l,r⟩|⟨l,r⟩|⟨l,k,r⟩ <;>
    rcases v with ⟨p,q⟩|⟨p,q⟩|⟨p,t,q⟩ <;> subst_vars <;> first | rfl | contradiction

omit [ZF M] [lang.Structure M] in
theorem switch_sym (u : Switch a b x y) : Switch a b y x := by
  rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨l,k,rfl⟩
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inr ⟨l,k,rfl⟩)

theorem perm_step (b : Bijection f n n) (o : edge f i a) (d : j ∈ₘ n) :
    ∃ g, Bijection g n n ∧ edge g i j ∧
      ∀ u v, edge f u v → v ≠ a → v ≠ j → edge g u v := by
  have total (v : M) (hv : v ∈ₘ n) : ∃ y, y ∈ₘ n ∧ Switch a j v y := by
    by_cases h : v = a
    · exact ⟨_,d,.inl ⟨h,rfl⟩⟩
    by_cases k : v = j
    · exact ⟨_,(b.1.val o).2,.inr (.inl ⟨k,rfl⟩)⟩
    exact ⟨_,hv,.inr (.inr ⟨h,k,rfl⟩)⟩
  obtain ⟨r,l,w⟩ := graph_of (Switch a j) (by iu884_formula) total (fun _ _ _ _ => switch_uniq)
  have h : Bijection r n n := by
    refine ⟨l,fun _ _ _ x y => switch_uniq (switch_sym ((w _ _).mp x).2)
      (switch_sym ((w _ _).mp y).2),?_⟩
    intro y hy
    obtain ⟨_,t,q⟩ := total _ hy
    exact ⟨_,(w _ _).mpr ⟨t,switch_sym q⟩⟩
  obtain ⟨g,l',w'⟩ := compose b.inj h.inj
  refine ⟨g,⟨l'.1,l'.2,?_⟩,(w' _ _).mpr ⟨_,o,(w _ _).mpr
    ⟨(b.1.val o).2,.inl ⟨rfl,rfl⟩⟩⟩,fun _ _ e t q => (w' _ _).mpr
      ⟨_,e,(w _ _).mpr ⟨(b.1.val e).2,.inr (.inr ⟨t,q,rfl⟩)⟩⟩⟩
  intro y hy
  obtain ⟨_,k⟩ := h.2.2 _ hy
  obtain ⟨_,e⟩ := b.2.2 _ (h.1.val k).1
  exact ⟨_,(w' _ _).mpr ⟨_,e,k⟩⟩

def Extends (r m n f : M) := Bijection f n n ∧ ∀ i j, i ∈ₘ m → edge r i j → edge f i j

theorem extend_perm (hm : m ∈ₘ ωₘ) (b : Injection r ωₘ ωₘ) (u : Sub m n)
    (k : ∀ i j, i ∈ₘ m → edge r i j → j ∈ₘ n) : ∃ f, Extends r m n f := by
  refine kfin_ind (k_nat _ hm) (fun S => ∃ f, Extends r S n f) (by iu884_formula) ?_ ?_
  · obtain ⟨f,h⟩ := identity n
    exact ⟨_,h,fun _ _ e => (zero _ e).elim⟩
  rintro S i T s hi t ⟨f,a,e⟩
  obtain ⟨j,w⟩ := b.1.2.1 _ (nat_sub _ hm _ hi)
  obtain ⟨v,m'⟩ := a.1.2.1 _ (u _ hi)
  obtain ⟨g,h,q,l⟩ := perm_step a m' (k _ _ hi w)
  refine ⟨g,h,?_⟩
  intro x y hx z
  by_cases o : x = i
  · subst x
    rwa [b.1.2.2 _ _ _ z w]
  have p := e _ _ (((t _).mp hx).resolve_right o) z
  exact l _ _ p (fun k => o (a.2.1 _ _ _ (k ▸ p) m')) (fun k => o (b.2 _ _ _ (k ▸ z) w))

def ExtendsAt (p m n j f : M) := ∃ r, edge p j r ∧ Extends r m n f

theorem perm_family (h : Moves p R) (hm : m ∈ₘ ωₘ) (c : Covers p m n) :
    ∃ G, Selects (ExtendsAt p m n) (num 64) G := by
  refine choose_finite (k_nat _ (num_nat 64)) _ (by iu884_formula) ?_
  intro j hj
  obtain ⟨r,e⟩ := h.1.2.1 _ hj
  obtain ⟨f,l⟩ := extend_perm hm
    (Graph.typed (B:=fun r => Bijection r ωₘ ωₘ) h.1 e).2.inj c.1 (fun _ _ => c.2 _ _ _ _ e)
  exact ⟨_,_,e,l⟩
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Action -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G : M}

def Permutes (G J n g A : M) := Functional G ∧
  (∀ j, j ∈ₘ J → ∃ f, edge G j f) ∧
  ∀ j f, edge G j f → j ∈ₘ J ∧ Bijection f n n ∧
    ∀ t x y, Sub t n → Image f t x → edge g (op j x) y → (t ∈ₘ A ↔ y ∈ₘ A)

omit [ZF M] in
theorem pull_of_image (b : Injection f n n) (s : Sub t n) (l : Image f t x) : Pull f x t := by
  intro i
  constructor
  · intro h
    obtain ⟨j,e⟩ := b.1.2.1 _ (s _ h)
    exact ⟨_,e,(b.read_image l e).mpr h⟩
  · rintro ⟨_,e,v⟩
    exact (b.read_image l e).mp v

theorem sign_perm (hn : n ∈ₘ ωₘ) (b : Bijection f n n) (s : Sub t n) (l : Image f t x)
    (a : Sub S n) (d : Image f S T) : Minus n T x ↔ Minus n S t := by
  have v := image_sign hn b.inj (sub_self _) (k_subset (k_nat _ hn) a) a
    (fun _ _ _ e => (b.1.val e).2) (pull_of_image b.inj s l) d
  have e : cap t n = t := ZF.ext fun i => (mem_cap t n i).trans (and_iff_left_of_imp (s _))
  rwa [e] at v

theorem perm_event (h : Moves p R) (hm : m ∈ₘ ωₘ) (c : Covers p m n)
    (a : FiniteAction p n g) (z : ∀ x, x ∈ₘ A ↔ x ∈ₘ power n ∧ Cyl m D x)
    (w : Selects (ExtendsAt p m n) (num 64) G) : Permutes G (num 64) n g A := by
  refine ⟨w.1,w.2.2,?_⟩
  intro j f e
  obtain ⟨hj,r,k,l,d⟩ := w.2.1 _ _ e
  have b := (Graph.typed (B:=fun r => Bijection r ωₘ ωₘ) h.1 k).2.inj
  refine ⟨hj,l,?_⟩
  intro t x y s v q
  obtain ⟨u,_,p'⟩ := b.pull x
  have ag : Agree m t y := by
    rw [a.1.2.2 _ _ _ q (a.2 _ _ _ _ k (op_mem.mp (a.1.val q).1).2 p')]
    intro i hi
    obtain ⟨o,y'⟩ := b.1.2.1 _ (nat_sub _ hm _ hi)
    rw [mem_cap,and_iff_left (c.1 _ hi),b.read_pull p' y',l.inj.read_image v (d _ _ hi y')]
  rw [z,z,and_iff_right (power_spec.mpr s),and_iff_right (a.1.val q).2]
  exact cyl_same ag

theorem fixed_event (h : Stationary g J (power n)) (A : M) :
    ∃ G, Permutes G J n g A ∧ ∀ j f S T, edge G j f → Sub S n → (Image f S T ↔ S = T) := by
  obtain ⟨f,m,e⟩ := graph_of (a:=n) (b:=n) (fun x y => x = y)
    (by iu884_formula) (fun x hx => ⟨x,hx,rfl⟩) (fun _ _ _ _ a b => a.symm.trans b)
  have idf : Bijection f n n :=
    ⟨m,fun _ _ _ a b => ((e _ _).mp a).2.trans ((e _ _).mp b).2.symm,
      fun _ hx => ⟨_,(e _ _).mpr ⟨hx,rfl⟩⟩⟩
  have t (S T : M) (s : Sub S n) : Image f S T ↔ S = T := by
    constructor
    · intro u
      apply ZF.ext
      intro i
      rw [u]
      refine ⟨fun v => ⟨_,v,(e _ _).mpr ⟨s _ v,rfl⟩⟩,?_⟩
      rintro ⟨_,p,q⟩
      exact ((e _ _).mp q).2 ▸ p
    · rintro rfl i
      refine ⟨fun v => ⟨_,v,(e _ _).mpr ⟨s _ v,rfl⟩⟩,?_⟩
      rintro ⟨_,p,q⟩
      exact ((e _ _).mp q).2 ▸ p
  obtain ⟨G,v,l⟩ := graph_of (a:=J) (b:=pair f f) (fun _ y => y = f)
    (by iu884_formula) (fun _ _ => ⟨f,pair_spec.mpr (.inl rfl),rfl⟩)
    (fun _ _ _ _ a b => a.trans b.symm)
  refine ⟨G,⟨v.2.2,v.2.1,?_⟩,?_⟩
  · intro j r p
    obtain ⟨a,rfl⟩ := (l _ _).mp p
    refine ⟨a,idf,?_⟩
    intro x y z s w k
    obtain rfl := (t _ _ s).mp w
    rw [h.1.2.2 _ _ _ k (h.2 _ _ a (power_spec.mpr s))]
  · intro j r S T p
    rw [((l _ _).mp p).2]
    exact t _ _
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Atoms -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G : M}

def Atom (b S x y : M) := ∃ t, IsOP x y t ∧ IsOP S t b
def Eligible (m b : M) := ∃ S t, IsOP S t b ∧ Sub S m ∧ S ≠ ∅ₘ
def Active (A b : M) := ∃ S x y, Atom b S x y ∧ Diff A x y
def Dark (n A b : M) := ∃ S x y, Atom b S x y ∧ (Minus n S x ↔ x ∈ₘ A)
def Coefficients (n A U C : M) :=
  (∀ b, b ∈ₘ U ↔ b ∈ₘ prod (power n) (prod (power n) (power n)) ∧ Active A b) ∧
  (∀ b, b ∈ₘ C ↔ b ∈ₘ U ∧ Dark n A b)

theorem atom_iff : Atom b S x y ↔ b = op S (op x y) := by
  constructor
  · rintro ⟨_,a,d⟩
    rw [op_spec.mp d,op_spec.mp a]
  · rintro rfl
    exact ⟨_,op_spec.mpr rfl,op_spec.mpr rfl⟩

theorem atom_unique (a : Atom b S x y) (d : Atom b T u v) : S = T ∧ x = u ∧ y = v := by
  have l := op_inj ((atom_iff.mp a).symm.trans (atom_iff.mp d))
  exact ⟨l.1,op_inj l.2⟩

theorem eligible_iff (h : Atom b S x y) : Eligible m b ↔ Sub S m ∧ S ≠ ∅ₘ := by
  rw [atom_iff.mp h]
  refine ⟨?_,fun e => ⟨_,_,op_spec.mpr rfl,e⟩⟩
  rintro ⟨_,_,w,e⟩
  obtain ⟨rfl,_⟩ := op_inj (op_spec.mp w)
  exact e

theorem coefficients_exist (hn : n ∈ₘ ωₘ) (A : M) : ∃ U C, KFin U ∧ Coefficients n A U C := by
  obtain ⟨U,t⟩ := separation (prod (power n) (prod (power n) (power n))) (Active A)
    (by iu884_formula)
  obtain ⟨C,w⟩ := separation U (Dark n A) (by iu884_formula)
  have h := (k_nat _ hn).power
  exact ⟨_,_,k_subset (h.product (h.product h)) (fun _ l => ((t _).mp l).1),t,w⟩

theorem atom_mem (k : Coefficients n A U C) (a : Atom b S x y) :
    b ∈ₘ U ↔ Sub S n ∧ Sub x n ∧ Sub y n ∧ Diff A x y := by
  rw [k.1]
  have h : Active A b ↔ Diff A x y := by
    refine ⟨?_,fun t => ⟨_,_,_,a,t⟩⟩
    rintro ⟨_,_,_,d,t⟩
    obtain ⟨_,rfl,rfl⟩ := atom_unique a d
    exact t
  rw [h,atom_iff.mp a,op_mem,op_mem,power_spec,power_spec,power_spec,and_assoc,and_assoc]

theorem atom_sign (k : Coefficients n A U C) (d : b ∈ₘ U) (a : Atom b S x y) :
    b ∈ₘ C ↔ (Minus n S x ↔ x ∈ₘ A) := by
  rw [k.2,and_iff_right d]
  refine ⟨?_,fun h => ⟨_,_,_,a,h⟩⟩
  rintro ⟨_,_,_,t,h⟩
  obtain ⟨rfl,rfl,_⟩ := atom_unique a t
  exact h

theorem atom_same (a : Atom b S x y) (d : Atom c T u v) : Same b c ↔ S = T := by
  rw [atom_iff.mp a,atom_iff.mp d]
  constructor
  · rintro ⟨_,_,_,l,r⟩
    exact (op_inj (op_spec.mp l)).1.trans (op_inj (op_spec.mp r)).1.symm
  · rintro rfl
    exact ⟨_,_,_,op_spec.mpr rfl,op_spec.mpr rfl⟩

def Outside (S m i : M) := i ∈ₘ S ∧ ¬i ∈ₘ m ∧ ∀ j, j ∈ₘ i → j ∈ₘ S → j ∈ₘ m

theorem outside_exists (d : ¬Sub S m) : ∃ i, Outside S m i := by
  obtain ⟨B,e⟩ := separation S (fun i => ¬ i ∈ₘ m) (by iu884_formula)
  have t : B ≠ ∅ₘ := fun q => d fun i hi => Classical.byContradiction fun z =>
    zero _ (q ▸ ((e i).mpr ⟨hi,z⟩))
  obtain ⟨i,h,l⟩ := foundation _ t
  exact ⟨i,((e i).mp h).1,((e i).mp h).2,fun j hj v => Classical.byContradiction
    fun r => l _ hj ((e j).mpr ⟨v,r⟩)⟩

theorem outside_unique (b : Tape S) (l : Outside S m i) (k : Outside S m j) : i = j := by
  rcases nat_compare _ (b _ l.1) _ (b _ k.1) with w|w|w
  · exact (l.2.1 (k.2.2 _ w l.1)).elim
  · exact w
  · exact (k.2.1 (l.2.2 _ w k.1)).elim

def Reflect (m b c : M) := ∃ S x y u v, Atom b S x y ∧ Atom c S u v ∧
  ((S = ∅ₘ ∧ x = v ∧ y = u) ∨ (∃ i, Outside S m i ∧ Toggle i x u ∧ y = v))

theorem reflect_sym (l : Reflect m b c) : Reflect m c b := by
  obtain ⟨_,_,_,_,_,a,d,w⟩ := l
  refine ⟨_,_,_,_,_,d,a,?_⟩
  rcases w with ⟨e,q,t⟩|⟨_,h,k,r⟩
  · exact .inl ⟨e,t.symm,q.symm⟩
  · exact .inr ⟨_,h,reverse_toggle k,r.symm⟩

theorem reflect_unique (hn : n ∈ₘ ωₘ) (k : Coefficients n A U C) (h : b ∈ₘ U)
    (l : Reflect m b c) (w : Reflect m b d) : c = d := by
  obtain ⟨_,_,_,_,_,a,e,t⟩ := l
  obtain ⟨_,_,_,_,_,p,q,r⟩ := w
  obtain ⟨rfl,rfl,rfl⟩ := atom_unique a p
  have v := sub_trans ((atom_mem k a).mp h).1 (nat_sub _ hn)
  rw [atom_iff.mp e,atom_iff.mp q]
  rcases t with ⟨s,j,f⟩|⟨i,o,u,z⟩ <;> rcases r with ⟨s',j',f'⟩|⟨i',o',u',z'⟩
  · rw [← j,← j',← f,← f']
  · exact (zero _ (s ▸ o'.1)).elim
  · exact (zero _ (s' ▸ o.1)).elim
  · obtain rfl := outside_unique v o o'
    rw [← z,← z',toggle_unique u u']
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Match -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G : M}

theorem reflect_total (hn : n ∈ₘ ωₘ) (k : Coefficients n A U C)
    (a : ∀ x, x ∈ₘ A ↔ x ∈ₘ power n ∧ Cyl m D x) (h : b ∈ₘ U) (d : ¬Eligible m b) :
    ∃ c, c ∈ₘ U ∧ Reflect m b c ∧ Same b c ∧ Diff C b c := by
  obtain ⟨S,x,y,l,e⟩ := ((k.1 _).mp h).2
  obtain ⟨s,t,w,_⟩ := (atom_mem k l).mp h
  by_cases z : S = ∅ₘ
  · subst S
    have r : Atom (op ∅ₘ (op y x)) ∅ₘ y x := atom_iff.mpr rfl
    have p := (atom_mem k r).mpr ⟨s,w,t,fun q => e q.symm⟩
    refine ⟨_,p,⟨_,_,_,_,_,l,r,.inl ⟨rfl,rfl,rfl⟩⟩,(atom_same l r).mpr rfl,?_⟩
    unfold Diff
    rw [atom_sign k h l,atom_sign k p r]
    simp only [trivial_sign _ _ hn,false_iff,not_iff_not]
    exact e
  obtain ⟨i,o⟩ := outside_exists (show ¬Sub S m from fun q => d ((eligible_iff l).mpr ⟨q,z⟩))
  obtain ⟨u,hu,g⟩ := toggle_exists (s _ o.1) t
  have r : Atom (op S (op u y)) S u y := atom_iff.mpr rfl
  have ag : Agree m x u := by
    intro j hj
    have q : j ≠ i := fun b => o.2.1 (b ▸ hj)
    rw [g]
    simp only [q,iff_false,not_not]
  have v : x ∈ₘ A ↔ u ∈ₘ A := by
    rw [a,a,and_iff_right (power_spec.mpr t),and_iff_right (power_spec.mpr hu)]
    exact cyl_same ag
  have p := (atom_mem k r).mpr ⟨s,hu,w,fun q => e (v.trans q)⟩
  refine ⟨_,p,⟨_,_,_,_,_,l,r,.inr ⟨_,o,g,rfl⟩⟩,(atom_same l r).mpr rfl,?_⟩
  unfold Diff
  rw [atom_sign k h l,atom_sign k p r,v,symmetric (S:=S) (x:=x),symmetric (S:=S) (x:=u)]
  have m' := toggle_sign g S _ hn
  have no : ¬(Minus n x S ↔ Minus n u S) := fun q => m'.mp q ⟨s _ o.1,o.1⟩
  tauto

theorem eligible_same (s : Same a b) (e : Eligible m a) : Eligible m b := by
  obtain ⟨_,_,_,p,q⟩ := s
  obtain ⟨_,_,k,h⟩ := e
  obtain ⟨rfl,_⟩ := op_inj ((op_spec.mp p).symm.trans (op_spec.mp k))
  exact ⟨_,_,q,h⟩

def PairRule (m g b c : M) := edge g b c ∨ (¬Eligible m b ∧ Reflect m b c)

theorem match_coefficients (hn : n ∈ₘ ωₘ) (k : Coefficients n A U C)
    (a : ∀ x, x ∈ₘ A ↔ x ∈ₘ power n ∧ Cyl m D x) (u : KFin U) :
    ∃ f, Matching U C f ∧ Saturates U C f U ∧
      ∀ b, b ∈ₘ U → ¬Paired f b → Eligible m b := by
  obtain ⟨V,v⟩ := separation U (Eligible m) (by iu884_formula)
  obtain ⟨g,t,w⟩ := saturate (k_subset u (fun _ e => ((v _).mp e).1)) C
  obtain ⟨f,l⟩ := separation (prod U U)
    (fun z => ∃ b c, IsOP b c z ∧ PairRule m g b c) (by iu884_formula)
  have e (b c : M) : edge f b c ↔ b ∈ₘ U ∧ c ∈ₘ U ∧ PairRule m g b c := by
    rw [edge_iff,l,op_mem,and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      ⟨?_,fun h => ⟨_,_,op_spec.mpr rfl,h⟩⟩
    rintro ⟨_,_,p,q⟩
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp p)
    exact q
  have ext (b c : M) (p : edge g b c) : edge f b c := by
    obtain ⟨_,i,j,_⟩ := t.2 _ _ p
    exact (e _ _).mpr ⟨((v _).mp i).1,((v _).mp j).1,.inl p⟩
  have act (b : M) (p : b ∈ₘ U) (q : ¬ Paired f b) : Eligible m b := by
    by_contra d
    obtain ⟨_,s,r,_⟩ := reflect_total hn k a p d
    exact q ⟨_,(e _ _).mpr ⟨p,s,.inr ⟨d,r⟩⟩⟩
  have lift (b : M) (v : Paired g b) : Paired f b := by
    obtain ⟨_,s⟩ := v
    exact ⟨_,ext _ _ s⟩
  refine ⟨f,⟨?_,?_⟩,?_,act⟩
  · intro b c d p q
    obtain ⟨s,_,x⟩ := (e _ _).mp p
    rcases x with r|⟨i,r⟩ <;> rcases ((e _ _).mp q).2.2 with l|⟨j,l⟩
    · exact t.1 _ _ _ r l
    · exact (j ((v _).mp (t.2 _ _ r).2.1).2).elim
    · exact (i ((v _).mp (t.2 _ _ l).2.1).2).elim
    · exact reflect_unique hn k s r l
  · intro b c p
    obtain ⟨s,d,r⟩ := (e _ _).mp p
    rcases r with r|⟨i,r⟩
    · exact ⟨ext _ _ (t.2 _ _ r).1,s,d,(t.2 _ _ r).2.2.2⟩
    obtain ⟨_,_,o,j,m⟩ := reflect_total hn k a s i
    obtain rfl := reflect_unique hn k s r o
    exact ⟨(e _ _).mpr ⟨d,s,.inr ⟨fun y => i (eligible_same (same_flip j) y),reflect_sym r⟩⟩,
      s,d,j,m⟩
  · intro b c p q s d
    by_cases z : Paired f b
    · exact .inl z
    have i := act _ p z
    exact (w _ _ ((v _).mpr ⟨p,i⟩) ((v _).mpr ⟨q,eligible_same s i⟩) s d).imp (lift _) (lift _)
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Weights -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G : M}

def AtKey (b T : M) := ∃ a, IsOP T a b
def Fiber (U f T D : M) := ∀ b, b ∈ₘ D ↔ b ∈ₘ U ∧ ¬Paired f b ∧ AtKey b T
def Entry (U f T e : M) :=
  ∃ v r D, IsOP v r e ∧ Fiber U f T D ∧ v ∈ₘ ωₘ ∧ Bijection r v D
def Number (G T v : M) := ∃ e r, edge G T e ∧ IsOP v r e
def IndexAt (G T i b : M) := ∃ e v r, edge G T e ∧ IsOP v r e ∧ edge r i b
def SignedCounts (U C f S sign G c : M) :=
  Family S ∧ MapOn c S ωₘ ∧ Selects (Entry U f) S G ∧
  (∀ T v, edge c T v ↔ T ∈ₘ S ∧ Number G T v) ∧
  (∀ b T, b ∈ₘ U → ¬Paired f b → AtKey b T → T ∈ₘ S ∧ (b ∈ₘ C ↔ T ∈ₘ sign))

theorem key_uniq (l : AtKey b T) (r : AtKey b S) : T = S := by
  obtain ⟨_,p⟩ := l
  obtain ⟨_,q⟩ := r
  exact (op_inj ((op_spec.mp p).symm.trans (op_spec.mp q))).1

theorem count_terms (hn : n ∈ₘ ωₘ) (k : Coefficients n A U C) (u : KFin U)
    (w : Saturates U C f U) (e : ∀ b, b ∈ₘ U → ¬Paired f b → Eligible m b) :
    ∃ S sign G c, SignedCounts U C f S sign G c ∧ ∀ T, T ∈ₘ S → Sub T m := by
  obtain ⟨S,l⟩ := separation (power n) (fun T => ∃ b, b ∈ₘ U ∧ ¬Paired f b ∧ AtKey b T)
    (by iu884_formula)
  have good (T : M) (h : T ∈ₘ S) : Sub T m ∧ T ≠ ∅ₘ := by
    obtain ⟨_,b,p,q,z⟩ := (l _).mp h
    obtain ⟨_,_,d,t⟩ := e b p q
    obtain rfl := key_uniq z ⟨_,d⟩
    exact t
  have s : Family S := by
    refine ⟨k_subset (k_nat _ hn).power (fun _ t => ((l _).mp t).1),?_⟩
    intro T h
    have t := power_spec.mp ((l _).mp h).1
    exact ⟨sub_trans t (nat_sub _ hn),finite_iff.mp (k_subset (k_nat _ hn) t),(good _ h).2⟩
  have entries (T : M) (_ : T ∈ₘ S) : ∃ y, Entry U f T y := by
    obtain ⟨D,d⟩ := separation U (fun b => ¬Paired f b ∧ AtKey b T) (by iu884_formula)
    obtain ⟨v,r,a,b⟩ := finite_iff.mp (k_subset u (fun _ t => ((d _).mp t).1))
    exact ⟨_,v,r,D,op_spec.mpr rfl,d,a,b⟩
  obtain ⟨G,g⟩ := choose_finite s.1 (Entry U f) (by iu884_formula) entries
  have total (T : M) (h : T ∈ₘ S) : ∃ v, v ∈ₘ ωₘ ∧ Number G T v := by
    obtain ⟨y,d⟩ := g.2.2 _ h
    obtain ⟨_,v,r,_,p,_,t,_⟩ := g.2.1 _ _ d
    exact ⟨_,t,_,_,d,p⟩
  have uniq (T : M) (_ : T ∈ₘ S) (v w : M) (a : Number G T v) (b : Number G T w) : v = w := by
    obtain ⟨_,_,t,p⟩ := a
    obtain ⟨_,_,z,q⟩ := b
    obtain rfl := g.1 _ _ _ t z
    exact (op_inj ((op_spec.mp p).symm.trans (op_spec.mp q))).1
  obtain ⟨c,cm,ce⟩ := graph_of (Number G) (by iu884_formula) total uniq
  obtain ⟨sign,b⟩ := separation S (fun T =>
    ∃ x, x ∈ₘ U ∧ ¬Paired f x ∧ AtKey x T ∧ x ∈ₘ C) (by iu884_formula)
  refine ⟨S,sign,G,c,⟨s,cm,g,ce,?_⟩,fun _ h => (good _ h).1⟩
  intro x T p q z
  obtain ⟨_,_,_,a,_⟩ := ((k.1 _).mp p).2
  have ht := ((atom_mem k a).mp p).1
  obtain ⟨_,_,a'⟩ := a
  obtain rfl := key_uniq z ⟨_,a'⟩
  have ts := (l _).mpr ⟨power_spec.mpr ht,_,p,q,z⟩
  refine ⟨ts,fun h => (b _).mpr ⟨ts,_,p,q,z,h⟩,?_⟩
  intro h
  obtain ⟨_,y,d,j,⟨_,r⟩,o⟩ := (b _).mp h
  by_contra v
  exact (w _ _ p d ⟨_,_,_,a',r⟩ (fun t => v (t.mpr o))).elim q j

variable {sign : M}

theorem indexed (d : SignedCounts U C f S sign G c) (_l : T ∈ₘ S) (k : Weight c T i) :
    ∃ b, IndexAt G T i b := by
  obtain ⟨v,p,t⟩ := k
  obtain ⟨_,_,_,q,e⟩ := (d.2.2.2.1 _ _).mp p
  obtain ⟨_,_,_,_,e',_,_,a⟩ := d.2.2.1.2.1 _ _ q
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp e).symm.trans (op_spec.mp e'))
  obtain ⟨_,w⟩ := a.1.2.1 _ t
  exact ⟨_,_,_,_,q,e,w⟩

theorem index_spec (d : SignedCounts U C f S sign G c) (a : IndexAt G T i b) :
    T ∈ₘ S ∧ Weight c T i ∧ b ∈ₘ U ∧ ¬Paired f b ∧ AtKey b T ∧ (b ∈ₘ C ↔ T ∈ₘ sign) := by
  obtain ⟨_,_,_,q,e,t⟩ := a
  obtain ⟨l,_,_,_,e',h,_,w⟩ := d.2.2.1.2.1 _ _ q
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp e).symm.trans (op_spec.mp e'))
  obtain ⟨p,k,m⟩ := (h _).mp (w.1.val t).2
  exact ⟨l,⟨_,(d.2.2.2.1 _ _).mpr ⟨l,_,_,q,e⟩,(w.1.val t).1⟩,p,k,m,
    (d.2.2.2.2 _ _ p k m).2⟩

theorem index_bij (d : SignedCounts U C f S sign G c)
    (l : IndexAt G T i b) (w : IndexAt G T j a) : i = j ↔ b = a := by
  obtain ⟨_,_,_,q,e,t⟩ := l
  obtain ⟨_,_,_,q',e',t'⟩ := w
  obtain rfl := d.2.2.1.1 _ _ _ q q'
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp e).symm.trans (op_spec.mp e'))
  obtain ⟨_,_,_,_,p,_,_,h⟩ := d.2.2.1.2.1 _ _ q
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp e).symm.trans (op_spec.mp p))
  exact ⟨fun u => h.1.2.2 _ _ _ (u ▸ t) t',fun u => h.2.1 _ _ _ (u ▸ t) t'⟩

theorem index_onto (d : SignedCounts U C f S sign G c)
    (p : b ∈ₘ U) (q : ¬Paired f b) (z : AtKey b T) : ∃ i, IndexAt G T i b := by
  obtain ⟨_,e⟩ := d.2.2.1.2.2 _ (d.2.2.2.2 _ _ p q z).1
  obtain ⟨_,_,_,_,r,h,_,a⟩ := d.2.2.1.2.1 _ _ e
  obtain ⟨_,w⟩ := a.2.2 _ ((h _).mpr ⟨p,q,z⟩)
  exact ⟨_,_,_,_,e,r,w⟩
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Side -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G : M}

def Side (G U B j b x y : M) := b ∈ₘ U ∧
  ∃ f S t, edge G j f ∧ Atom b S t y ∧ Image f S B ∧ Image f t x
def Slot (G U B j b : M) := ∃ x y, Side G U B j b x y

theorem side_out (h : Permutes G J n g A) (a : Coefficients n A U C)
    (l : Side G U B j b x y) :
    j ∈ₘ J ∧ Sub B n ∧ Sub x n ∧ Sub y n := by
  obtain ⟨k,f,_,_,e,w,r,s⟩ := l
  obtain ⟨i,v,_⟩ := h.2.2 _ _ e
  have t {b c : M} (o : Image f b c) : Sub c n := by
    intro u p
    obtain ⟨_,_,q⟩ := (o _).mp p
    exact (v.1.val q).2
  exact ⟨i,t r,t s,((atom_mem a w).mp k).2.2.1⟩

theorem side_read (hn : n ∈ₘ ωₘ) (h : Permutes G J n g A) (a : Coefficients n A U C)
    (l : Side G U B j b x y) (q : edge g (op j x) u) :
    Diff A u y ∧ (b ∈ₘ C ↔ (Minus n B x ↔ u ∈ₘ A)) := by
  obtain ⟨k,_,_,_,e,w,r,s⟩ := l
  obtain ⟨_,v,o⟩ := h.2.2 _ _ e
  obtain ⟨d,t,_,m⟩ := (atom_mem a w).mp k
  unfold Diff
  rw [atom_sign a k w,sign_perm hn v t s d r,← o _ _ _ t s q]
  exact ⟨m,Iff.rfl⟩

theorem side_exists (h : Permutes G J n g A) (a : Coefficients n A U C)
    (i : j ∈ₘ J) (d : Sub B n) (s : Sub x n) (t : Sub y n)
    (q : edge g (op j x) u) (w : Diff A u y) : ∃ b, Side G U B j b x y := by
  obtain ⟨f,e⟩ := h.2.1 _ i
  obtain ⟨_,v,o⟩ := h.2.2 _ _ e
  obtain ⟨S,l,r,_⟩ := v.preimage d
  obtain ⟨z,k,p,_⟩ := v.preimage s
  have m : Atom (op S (op z y)) S z y := atom_iff.mpr rfl
  unfold Diff at w
  rw [← o _ _ _ k p q] at w
  exact ⟨_,(atom_mem a m).mpr ⟨l,k,t,w⟩,_,_,_,e,m,r,p⟩

theorem side_uniq (h : Permutes G J n g A) (a : Coefficients n A U C)
    (l : Side G U B j b x y) (q : Side G U B j c x y) : b = c := by
  obtain ⟨k,_,_,_,e,w,r,s⟩ := l
  obtain ⟨k',_,_,_,e',w',r',s'⟩ := q
  obtain rfl := h.1 _ _ _ e e'
  have v := (h.2.2 _ _ e).2.1.inj
  obtain ⟨d,t,_⟩ := (atom_mem a w).mp k
  obtain ⟨d',t',_⟩ := (atom_mem a w').mp k'
  obtain rfl := v.image_injective d d' r r'
  obtain rfl := v.image_injective t t' s s'
  exact (atom_iff.mp w).trans (atom_iff.mp w').symm

theorem side_inj (h : Functional G) (l : Side G U B j b x y) (q : Side G U D j b t z) :
    B = D ∧ x = t ∧ y = z := by
  obtain ⟨_,_,_,_,e,w,r,s⟩ := l
  obtain ⟨_,_,_,_,e',w',r',s'⟩ := q
  obtain rfl := h _ _ _ e e'
  obtain ⟨rfl,rfl,rfl⟩ := atom_unique w w'
  exact ⟨ZF.ext fun _ => (r _).trans (r' _).symm,ZF.ext fun _ => (s _).trans (s' _).symm,rfl⟩

theorem slot_change (h : Permutes G J n g A) (a : Coefficients n A U C)
    (l : Slot G U B j b) (q : Same b c) (p : c ∈ₘ U) : Slot G U B j c := by
  obtain ⟨_,_,_,_,_,_,e,w,r,_⟩ := l
  obtain ⟨_,_,_,w',_⟩ := ((a.1 _).mp p).2
  obtain rfl := (atom_same w w').mp q
  obtain ⟨_,_,v⟩ := (h.2.2 _ _ e).2.1.inj.image ((atom_mem a w').mp p).2.1
  exact ⟨_,_,p,_,_,_,e,w',r,v⟩

def Place (q B j k x t y z : M) := ∃ d p a b c, IsOP B d q ∧ IsOP t p d ∧
  IsOP j k a ∧ IsOP y z b ∧ IsOP x b c ∧ IsOP a c p

def Record (G U q B j k b c : M) :=
  ∃ x t y z, Place q B j k x t y z ∧ Side G U B j b x y ∧ Side G U B k c t z

theorem place_iff : Place p B j k x t y z ↔
    p = op B (op t (op (op j k) (op x (op y z)))) := by
  constructor
  · rintro ⟨_,_,_,_,_,i,l,d,b,c,e⟩
    rw [op_spec.mp i,op_spec.mp l,op_spec.mp e,op_spec.mp c,op_spec.mp b,op_spec.mp d]
  · rintro rfl
    exact ⟨_,_,_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl,
      op_spec.mpr rfl,op_spec.mpr rfl⟩

theorem record_uniq {j' k' : M} (h : Permutes G J n g A) (a : Coefficients n A U C)
    (l : Record G U p B j k b c) (q : Record G U p D j' k' x y) :
    B = D ∧ j = j' ∧ k = k' ∧ b = x ∧ c = y := by
  obtain ⟨_,_,_,_,u,v,w⟩ := l
  obtain ⟨_,_,_,_,u',v',w'⟩ := q
  obtain ⟨rfl,d⟩ := op_inj ((place_iff.mp u).symm.trans (place_iff.mp u'))
  obtain ⟨rfl,e⟩ := op_inj d
  obtain ⟨f,g⟩ := op_inj e
  obtain ⟨rfl,rfl⟩ := op_inj f
  obtain ⟨rfl,s⟩ := op_inj g
  obtain ⟨rfl,rfl⟩ := op_inj s
  exact ⟨rfl,rfl,rfl,side_uniq h a v v',side_uniq h a w w'⟩

theorem record_inj (h : Functional G)
    (l : Record G U p B j k b c) (q : Record G U o B j k b c) : p = o := by
  obtain ⟨_,_,_,_,u,v,w⟩ := l
  obtain ⟨_,_,_,_,u',v',w'⟩ := q
  obtain ⟨_,rfl,rfl⟩ := side_inj h v v'
  obtain ⟨_,rfl,rfl⟩ := side_inj h w w'
  exact (place_iff.mp u).trans (place_iff.mp u').symm

theorem record_exists (l : Slot G U B j b) (r : Slot G U B k c) : ∃ p, Record G U p B j k b c := by
  obtain ⟨_,_,v⟩ := l
  obtain ⟨_,_,w⟩ := r
  exact ⟨_,_,_,_,_,place_iff.mpr rfl,v,w⟩
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Reindex -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G : M}

def Displays (G U C X Y : M) :=
  (∀ p, p ∈ₘ X ↔ ∃ B j k b c, Record G U p B j k b c ∧ ¬Diff C b c) ∧
  (∀ p, p ∈ₘ Y ↔ ∃ B j k b c, Record G U p B j k b c ∧ Diff C b c)

theorem signs (a b c d : Prop) :
    ((a ↔ b) ↔ ¬¬(c ↔ d)) ↔ ¬¬((a ↔ c) ↔ (b ↔ d)) := by
  by_cases u : a <;> by_cases v : c <;> simp only [u,v,iff_true,true_iff,iff_false,
    false_iff,not_not] <;> tauto

variable {H : M}

theorem record_read (hn : n ∈ₘ ωₘ) (h : Permutes G J n g A) (a : Coefficients n A U C)
    (l : MapOn g (prod J (power n)) (power n)) (t : Keys g J (power n) A V H F f)
    (r : Record G U p B j k b c) :
    p ∈ₘ prod (power n) V ∧ (Expanded n F f H p ↔ ¬Diff C b c) := by
  obtain ⟨x,w,y,z,o,s,q⟩ := r
  obtain ⟨hj,hB,hx,hy⟩ := side_out h a s
  obtain ⟨hk,_,hw,hz⟩ := side_out h a q
  obtain ⟨u,e⟩ := l.2.1 _ (op_mem.mpr ⟨hj,power_spec.mpr hx⟩)
  obtain ⟨v,e'⟩ := l.2.1 _ (op_mem.mpr ⟨hk,power_spec.mpr hw⟩)
  obtain ⟨d,dl⟩ := side_read hn h a s e
  obtain ⟨d',dr⟩ := side_read hn h a q e'
  let o' := op (op j k) (op x (op y z))
  have w' : Wide g (op w o') x w y z u v := wide_frame.mpr ⟨j,k,rfl,e,e'⟩
  have oV : op w o' ∈ₘ V := (t.1 _).mpr ⟨op_mem.mpr ⟨power_spec.mpr hw,
    op_mem.mpr ⟨op_mem.mpr ⟨hj,hk⟩,op_mem.mpr ⟨power_spec.mpr hx,
      op_mem.mpr ⟨power_spec.mpr hy,power_spec.mpr hz⟩⟩⟩⟩,_,_,_,_,_,_,w',d,d'⟩
  have pH : op w o' ∈ₘ H ↔ ¬Diff A u v := by
    rw [t.2.1,and_iff_right oV]
    refine ⟨?_,fun b => ⟨_,_,_,_,_,_,w',b⟩⟩
    rintro ⟨_,_,_,_,_,_,d,b⟩
    obtain ⟨_,_,_,_,rfl,rfl⟩ := wide_unique l.2.2 w' d
    exact b
  have i := (t.2.2.2.2.1 _ _).mpr ⟨oV,_,_,_,_,_,w'⟩
  have m := (t.2.2.2.2.2 _ _).mpr ⟨oV,_,_,_,_,_,w'⟩
  rw [place_iff.mp o]
  refine ⟨op_mem.mpr ⟨power_spec.mpr hB,oV⟩,?_⟩
  change Expanded n F f H (op B (op w o')) ↔ _
  rw [expanded_iff t.2.2.1.2.2 t.2.2.2.1.2.2 i m,pH]
  unfold Diff
  rw [dl,dr]
  exact signs _ _ _ _

theorem read_record (h : Permutes G J n g A) (a : Coefficients n A U C)
    (t : Keys g J (power n) A V H F f) (d : p ∈ₘ prod (power n) V) :
    ∃ B j k b c, Record G U p B j k b c := by
  obtain ⟨B,w,hB,o,rfl⟩ := prod_elim d
  obtain ⟨q,x,r,y,z,u,v,e,l,m⟩ := (t.1 _).mp o
  obtain ⟨_,_,o',rfl,i⟩ := wide_mem q e
  obtain ⟨j,k,rfl,jx,kr⟩ := wide_frame.mp e
  obtain ⟨a',b'⟩ := op_mem.mp i
  obtain ⟨hj,hk⟩ := op_mem.mp a'
  obtain ⟨hx,b''⟩ := op_mem.mp b'
  obtain ⟨hy,hz⟩ := op_mem.mp b''
  obtain ⟨_,s⟩ := side_exists h a hj (power_spec.mp hB) (power_spec.mp hx) (power_spec.mp hy) jx l
  obtain ⟨_,s'⟩ := side_exists h a hk (power_spec.mp hB)
    (power_spec.mp (op_mem.mp q).1) (power_spec.mp hz) kr m
  exact ⟨_,_,_,_,_,_,_,_,_,place_iff.mpr rfl,s,s'⟩

theorem reindex (hn : n ∈ₘ ωₘ) (h : Permutes G J n g A) (a : Coefficients n A U C)
    (l : MapOn g (prod J (power n)) (power n)) (t : Keys g J (power n) A V H F f)
    (w : Expansion n V F f H X Y) : Displays G U C X Y := by
  constructor
  · intro p
    rw [w.1]
    constructor
    · rintro ⟨d,e⟩
      obtain ⟨_,_,_,_,_,r⟩ := read_record h a t d
      exact ⟨_,_,_,_,_,r,(record_read hn h a l t r).2.mp e⟩
    · rintro ⟨_,_,_,_,_,r,e⟩
      obtain ⟨p',q⟩ := record_read hn h a l t r
      exact ⟨p',q.mpr e⟩
  · intro p
    rw [w.2]
    constructor
    · rintro ⟨d,e⟩
      obtain ⟨_,_,_,_,_,r⟩ := read_record h a t d
      exact ⟨_,_,_,_,_,r,Classical.byContradiction (fun z => e ((record_read hn h a l t r).2.mpr z))⟩
    · rintro ⟨_,_,_,_,_,r,e⟩
      obtain ⟨p',q⟩ := record_read hn h a l t r
      exact ⟨p',fun z => q.mp z e⟩
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Cancel -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G : M}

def Remains (G U f p : M) := ∃ B j k b c,
  Record G U p B j k b c ∧ ¬Paired f b ∧ ¬Paired f c
def ReplacePair (G U f p o : M) := ∃ B j k b c d e,
  Record G U p B j k b c ∧ Record G U o B j k d e ∧ Exchange f b c d e

omit [ZF M] in
theorem replace_sym (m : Matching U C f) (u : ReplacePair G U f p o) :
    ReplacePair G U f o p := by
  obtain ⟨_,_,_,_,_,_,_,l,r,e⟩ := u
  exact ⟨_,_,_,_,_,_,_,r,l,back_exchange m e⟩

theorem replace_unique (h : Permutes G J n g A) (a : Coefficients n A U C)
    (m : Matching U C f) (u : ReplacePair G U f p o) (v : ReplacePair G U f p t) : o = t := by
  obtain ⟨_,_,_,_,_,_,_,l,r,e⟩ := u
  obtain ⟨_,_,_,_,_,_,_,l',r',e'⟩ := v
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := record_uniq h a l l'
  obtain ⟨rfl,rfl⟩ := exchange_unique m e e'
  exact record_inj h.1 r r'

theorem remains_iff (h : Permutes G J n g A) (a : Coefficients n A U C)
    (r : Record G U p B j k b c) : Remains G U f p ↔ ¬Paired f b ∧ ¬Paired f c := by
  refine ⟨?_,fun w => ⟨_,_,_,_,_,r,w⟩⟩
  rintro ⟨_,_,_,_,_,t,w⟩
  obtain ⟨_,_,_,rfl,rfl⟩ := record_uniq h a r t
  exact w

theorem replace_exists (h : Permutes G J n g A) (a : Coefficients n A U C)
    (m : Matching U C f) (r : Record G U p B j k b c) (w : ¬Remains G U f p) :
    ∃ o d e, Record G U o B j k d e ∧ ReplacePair G U f p o ∧
      ¬Remains G U f o ∧ (Diff C d e ↔ ¬Diff C b c) := by
  have l : Slot G U B j b ∧ Slot G U B k c := by
    obtain ⟨_,_,_,_,_,x,y⟩ := r
    exact ⟨⟨_,_,x⟩,⟨_,_,y⟩⟩
  by_cases u : Paired f c
  · obtain ⟨e,t⟩ := u
    obtain ⟨i,_,q,s,d⟩ := m.2 _ _ t
    obtain ⟨o,y⟩ := record_exists l.1 (slot_change h a l.2 s q)
    refine ⟨o,_,_,y,⟨_,_,_,_,_,_,_,r,y,.inl ⟨rfl,t⟩⟩,
      fun z => ((remains_iff h a y).mp z).2 ⟨_,i⟩,?_⟩
    unfold Diff at d ⊢
    tauto
  · have z : Paired f b := Classical.byContradiction fun t => w ((remains_iff h a r).mpr ⟨t,u⟩)
    obtain ⟨e,t⟩ := z
    obtain ⟨i,_,q,s,d⟩ := m.2 _ _ t
    obtain ⟨o,y⟩ := record_exists (slot_change h a l.1 s q) l.2
    refine ⟨o,_,_,y,⟨_,_,_,_,_,_,_,r,y,.inr ⟨u,rfl,t⟩⟩,
      fun z => ((remains_iff h a y).mp z).1 ⟨_,i⟩,?_⟩
    unfold Diff at d ⊢
    tauto

def Reduced (G U C f P N : M) :=
  (∀ p, p ∈ₘ P ↔ ∃ B j k b c, Record G U p B j k b c ∧ ¬Paired f b ∧ ¬Paired f c ∧ ¬Diff C b c) ∧
  (∀ p, p ∈ₘ N ↔ ∃ B j k b c, Record G U p B j k b c ∧ ¬Paired f b ∧ ¬Paired f c ∧ Diff C b c)
def Cancels (X Y P N : M) := ∃ L R h, DisjointSum X L P ∧ DisjointSum Y R N ∧ Bijection h L R

theorem partition (G U f X : M) : ∃ L P, DisjointSum X L P ∧
    (∀ p, p ∈ₘ L ↔ p ∈ₘ X ∧ ¬Remains G U f p) ∧
    (∀ p, p ∈ₘ P ↔ p ∈ₘ X ∧ Remains G U f p) := by
  obtain ⟨L,l⟩ := separation X (fun p => ¬Remains G U f p) (by iu884_formula)
  obtain ⟨P,r⟩ := separation X (Remains G U f) (by iu884_formula)
  refine ⟨L,P,⟨?_,fun i a b => ((l i).mp a).2 ((r i).mp b).2⟩,l,r⟩
  intro p
  rw [l,r]
  tauto

theorem reduce_pairs (h : Permutes G J n g A) (a : Coefficients n A U C)
    (m : Matching U C f) (d : Displays G U C X Y) :
    ∃ P N, Cancels X Y P N ∧ Reduced G U C f P N := by
  obtain ⟨L,P,u,l,p⟩ := partition G U f X
  obtain ⟨R,N,v,r,q⟩ := partition G U f Y
  have t (x : M) (hx : x ∈ₘ L) : ∃ y, y ∈ₘ R ∧ ReplacePair G U f x y := by
    obtain ⟨k,s⟩ := (l _).mp hx
    obtain ⟨_,_,_,_,_,b,z⟩ := (d.1 _).mp k
    obtain ⟨_,_,_,b',e,j,w⟩ := replace_exists h a m b s
    exact ⟨_,(r _).mpr ⟨(d.2 _).mpr ⟨_,_,_,_,_,b',w.mpr z⟩,j⟩,e⟩
  obtain ⟨H,b,i⟩ := graph_of (ReplacePair G U f) (by iu884_formula) t
    (fun _ _ _ _ => replace_unique h a m)
  refine ⟨P,N,⟨L,R,H,u,v,b,fun _ _ _ s t => replace_unique h a m
    (replace_sym m ((i _ _).mp s).2) (replace_sym m ((i _ _).mp t).2),?_⟩,?_,?_⟩
  · intro y hy
    obtain ⟨k,s⟩ := (r _).mp hy
    obtain ⟨_,_,_,_,_,b,z⟩ := (d.2 _).mp k
    obtain ⟨_,_,_,b',e,j,w⟩ := replace_exists h a m b s
    exact ⟨_,(i _ _).mpr ⟨(l _).mpr ⟨(d.1 _).mpr ⟨_,_,_,_,_,b',fun z' => w.mp z' z⟩,j⟩,
      replace_sym m e⟩⟩
  · intro x
    rw [p,d.1]
    constructor
    · rintro ⟨⟨_,_,_,_,_,o,z⟩,s⟩
      obtain ⟨t,k⟩ := (remains_iff h a o).mp s
      exact ⟨_,_,_,_,_,o,t,k,z⟩
    · rintro ⟨_,_,_,_,_,o,t,k,z⟩
      exact ⟨⟨_,_,_,_,_,o,z⟩,⟨_,_,_,_,_,o,t,k⟩⟩
  · intro x
    rw [q,d.2]
    constructor
    · rintro ⟨⟨_,_,_,_,_,o,z⟩,s⟩
      obtain ⟨t,k⟩ := (remains_iff h a o).mp s
      exact ⟨_,_,_,_,_,o,t,k,z⟩
    · rintro ⟨_,_,_,_,_,o,t,k,z⟩
      exact ⟨⟨_,_,_,_,_,o,z⟩,⟨_,_,_,_,_,o,t,k⟩⟩
end
end InvariantsUniversality.Internal884.Walsh

/-! ## MoveBound -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G sign Z H I q l : M}

theorem slot_index (d : SignedCounts U C f S sign Z c)
    (s : Slot G U B j b) (e : ¬Paired f b) : ∃ T i, IndexAt Z T i b := by
  obtain ⟨_,_,u,_,_,_,_,⟨_,_,h⟩,_⟩ := s
  obtain ⟨_,v⟩ := index_onto d u e ⟨_,h⟩
  exact ⟨_,_,v⟩

theorem slot_image (a : Coefficients n A U C)
    (s : Slot G U B j b) (t : AtKey b T) : Sub T n ∧ ∃ r, edge G j r ∧ Image r T B := by
  obtain ⟨_,_,u,_,_,_,e,w,r,_⟩ := s
  have l := ((atom_mem a w).mp u).1
  obtain ⟨_,_,d⟩ := w
  obtain rfl := key_uniq t ⟨_,d⟩
  exact ⟨l,_,e,r⟩

theorem slot_travel (h : Moves p R) (hm : m ∈ₘ ωₘ)
    (k : Selects (ExtendsAt p m n) (num 64) G) (a : Coefficients n A U C)
    (s : Slot G U B j b) (t : AtKey b T) (w : Sub T m) : Travel p T j B := by
  obtain ⟨_,r,e,u⟩ := slot_image a s t
  obtain ⟨hj,r',l,br,v⟩ := k.2.1 _ _ e
  have o := (Graph.typed (B:=fun r => Bijection r ωₘ ωₘ) h.1 l).2
  refine ⟨hj,_,l,?_⟩
  intro y
  rw [u]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  refine ⟨?_,v _ _ (w _ hi)⟩
  intro z
  obtain ⟨_,q⟩ := o.1.2.1 _ (nat_sub _ hm _ (w _ hi))
  rwa [br.1.2.2 _ _ _ z (v _ _ (w _ hi) q)]

def Transfer (G U Z x y : M) := ∃ B j k b d T V i l u v,
  Record G U x B j k b d ∧ IndexAt Z T i b ∧ IndexAt Z V l d ∧
    Packet u B T j i ∧ Packet v B V k l ∧ IsOP u v y

theorem idx_uniq (d : SignedCounts U C f S sign Z c)
    (u : IndexAt Z T i b) (v : IndexAt Z V l b) : T = V ∧ i = l := by
  obtain rfl := key_uniq (index_spec d u).2.2.2.2.1 (index_spec d v).2.2.2.2.1
  exact ⟨rfl,(index_bij d u v).mpr rfl⟩

theorem transfer_uniq (h : Permutes G J n g A) (a : Coefficients n A U C)
    (d : SignedCounts U C f S sign Z c) (u : Transfer G U Z x y)
    (v : Transfer G U Z x z) : y = z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,r,t,s,p,q,e⟩ := u
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,r',t',s',p',q',e'⟩ := v
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := record_uniq h a r r'
  obtain ⟨rfl,rfl⟩ := idx_uniq d t t'
  obtain ⟨rfl,rfl⟩ := idx_uniq d s s'
  rw [op_spec.mp e,op_spec.mp e',packet_iff.mp p,packet_iff.mp p',packet_iff.mp q,packet_iff.mp q']

theorem transfer_inj (h : Functional G) (d : SignedCounts U C f S sign Z c)
    (u : Transfer G U Z x z) (v : Transfer G U Z y z) : x = y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,r,t,s,p,q,e⟩ := u
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,r',t',s',p',q',e'⟩ := v
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp e).symm.trans (op_spec.mp e'))
  obtain ⟨rfl,rfl,rfl,rfl⟩ := packet_inj p p'
  obtain ⟨_,rfl,rfl,rfl⟩ := packet_inj q q'
  obtain rfl := (index_bij d t t').mp rfl
  obtain rfl := (index_bij d s s').mp rfl
  exact record_inj h r r'

omit [ZF M] in
theorem slots_of_record (v : Record G U x B j k b d) : Slot G U B j b ∧ Slot G U B k d := by
  obtain ⟨_,_,_,_,_,s,t⟩ := v
  exact ⟨⟨_,_,s⟩,⟨_,_,t⟩⟩

theorem moved_bound (h : Moves p R) (hm : m ∈ₘ ωₘ)
    (k : Selects (ExtendsAt p m n) (num 64) G) (a : Coefficients n A U C)
    (per : Permutes G (num 64) n g A) (d : SignedCounts U C f S sign Z c)
    (l : ∀ t, t ∈ₘ S → Sub t m) (t : Tokens S c p H) (w : OutputNorm H W)
    (r : Reduced G U C f P N) : Embeds P W := by
  have unit (b j B T i : M) (s : Slot G U B j b) (v : IndexAt Z T i b) :
      op B (op T (op j i)) ∈ₘ H := by
    obtain ⟨u,m',_,_,q,_⟩ := index_spec d v
    exact (t _).mpr ⟨_,_,_,_,packet_iff.mpr rfl,u,m',slot_travel h hm k a s q (l _ u)⟩
  have total (x : M) (hx : x ∈ₘ P) : ∃ y, y ∈ₘ W ∧ Transfer G U Z x y := by
    obtain ⟨_,_,_,_,_,v,m',n',_⟩ := (r.1 _).mp hx
    obtain ⟨s,s'⟩ := slots_of_record v
    obtain ⟨_,_,u⟩ := slot_index d s m'
    obtain ⟨_,_,u'⟩ := slot_index d s' n'
    exact ⟨_,(w _).mpr ⟨_,_,op_spec.mpr rfl,unit _ _ _ _ _ s u,unit _ _ _ _ _ s' u',
      _,_,_,op_spec.mpr rfl,op_spec.mpr rfl⟩,_,_,_,_,_,_,_,_,_,_,_,v,u,u',
      packet_iff.mpr rfl,packet_iff.mpr rfl,op_spec.mpr rfl⟩
  obtain ⟨_,b,v⟩ := graph_of (Transfer G U Z) (by iu884_formula) total
    (fun _ _ _ _ => transfer_uniq per a d)
  exact ⟨_,b,fun _ _ _ u v' => transfer_inj per.1 d ((v _ _).mp u).2 ((v _ _).mp v').2⟩
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Center -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G sign Z H I q l : M}

def FixedKeys (G n : M) := ∀ j f S T, edge G j f → Sub S n → (Image f S T ↔ S = T)

theorem fixed_slot (h : Permutes G J n g A) (a : Coefficients n A U C)
    (w : FixedKeys G n) (d : SignedCounts U C f S sign Z c)
    (l : IndexAt Z B i b) (e : j ∈ₘ J) : Slot G U B j b := by
  obtain ⟨_,_,u,_,q,_⟩ := index_spec d l
  obtain ⟨_,_,_,t,_⟩ := ((a.1 _).mp u).2
  obtain ⟨s,r,_⟩ := (atom_mem a t).mp u
  have z : ∀ T x y, Atom b T x y → B = T := by
    rintro _ _ _ ⟨_,_,p⟩
    exact key_uniq q ⟨_,p⟩
  obtain rfl := z _ _ _ t
  obtain ⟨_,p⟩ := h.2.1 _ e
  exact ⟨_,_,u,_,_,_,p,t,(w _ _ _ _ p s).mpr rfl,(w _ _ _ _ p r).mpr rfl⟩

theorem no_fixed_minus (a : Coefficients n A U C)
    (w : FixedKeys G n) (d : SignedCounts U C f S sign Z c)
    (r : Reduced G U C f P N) : N = ∅ₘ := by
  have sg (B j b : M) (s : Slot G U B j b) (y : ¬Paired f b) : b ∈ₘ C ↔ B ∈ₘ sign := by
    obtain ⟨_,_,e⟩ := slot_index d s y
    obtain ⟨_,_,_,_,l,z⟩ := index_spec d e
    obtain ⟨t,_,q,u⟩ := slot_image a s l
    rwa [← (w _ _ _ _ q t).mp u]
  apply no_empty
  intro x hx
  obtain ⟨_,_,_,_,_,k,t,v,l⟩ := (r.2 _).mp hx
  obtain ⟨u,u'⟩ := slots_of_record k
  exact (l ((sg _ _ _ u t).trans (sg _ _ _ u' v).symm)).elim

def UnitSquare (x j k B i l : M) := ∃ a b r, IsOP j k a ∧ IsOP i l b ∧ IsOP B b r ∧ IsOP a r x
def RealizeSquare (G U Z x y : M) := ∃ j k B i l b d, UnitSquare x j k B i l ∧
  Record G U y B j k b d ∧ IndexAt Z B i b ∧ IndexAt Z B l d

theorem unit_square_iff : UnitSquare x j k B i l ↔ x = op (op j k) (op B (op i l)) := by
  constructor
  · rintro ⟨_,_,_,a,b,c,d⟩
    rw [op_spec.mp d,op_spec.mp a,op_spec.mp c,op_spec.mp b]
  · rintro rfl
    exact ⟨_,_,_,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩

theorem square_uniq (h : Functional G) (d : SignedCounts U C f S sign Z c)
    (l : RealizeSquare G U Z x y) (r : RealizeSquare G U Z x z) : y = z := by
  obtain ⟨_,_,_,_,_,_,_,u,v,t,q⟩ := l
  obtain ⟨_,_,_,_,_,_,_,u',v',t',q'⟩ := r
  obtain ⟨p,k⟩ := op_inj ((unit_square_iff.mp u).symm.trans (unit_square_iff.mp u'))
  obtain ⟨rfl,rfl⟩ := op_inj p
  obtain ⟨rfl,s⟩ := op_inj k
  obtain ⟨rfl,rfl⟩ := op_inj s
  obtain rfl := (index_bij d t t').mp rfl
  obtain rfl := (index_bij d q q').mp rfl
  exact record_inj h v v'

theorem square_inj (h : Permutes G J n g A) (a : Coefficients n A U C)
    (d : SignedCounts U C f S sign Z c)
    (l : RealizeSquare G U Z x z) (r : RealizeSquare G U Z y z) : x = y := by
  obtain ⟨_,_,_,_,_,_,_,u,v,t,q⟩ := l
  obtain ⟨_,_,_,_,_,_,_,u',v',t',q'⟩ := r
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := record_uniq h a v v'
  obtain rfl := (index_bij d t t').mpr rfl
  obtain rfl := (index_bij d q q').mpr rfl
  exact (unit_square_iff.mp u).trans (unit_square_iff.mp u').symm

theorem fixed_bound (h : Permutes G J n g A) (a : Coefficients n A U C)
    (w : FixedKeys G n) (d : SignedCounts U C f S sign Z c)
    (l : SquareSum S c D) (r : Reduced G U C f P N) : Embeds (prod (prod J J) D) P := by
  have total (x : M) (hx : x ∈ₘ prod (prod J J) D) : ∃ y, y ∈ₘ P ∧ RealizeSquare G U Z x y := by
    obtain ⟨o,v,e,q,rfl⟩ := prod_elim hx
    obtain ⟨j,k,hj,hk,rfl⟩ := prod_elim e
    obtain ⟨B,i,m,b,u,t,_,p,z⟩ := (l _).mp q
    obtain ⟨_,s⟩ := indexed d b u
    obtain ⟨_,s'⟩ := indexed d b t
    obtain ⟨_,o'⟩ := record_exists (fixed_slot h a w d s hj) (fixed_slot h a w d s' hk)
    obtain ⟨_,_,_,v,_,e⟩ := index_spec d s
    obtain ⟨_,_,_,v',_,e'⟩ := index_spec d s'
    rw [op_spec.mp z,op_spec.mp p]
    exact ⟨_,(r.1 _).mpr ⟨_,_,_,_,_,o',v,v',fun t => t (e.trans e'.symm)⟩,
      _,_,_,_,_,_,_,unit_square_iff.mpr rfl,o',s,s'⟩
  obtain ⟨_,m,v⟩ := graph_of (RealizeSquare G U Z) (by iu884_formula) total
    (fun _ _ _ _ => square_uniq h.1 d)
  exact ⟨_,m,fun _ _ _ l r => square_inj h a d ((v _ _).mp l).2 ((v _ _).mp r).2⟩
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Add -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G sign Z H I q l : M}

theorem left_tag : op ∅ₘ x ∈ₘ tagged A B ↔ x ∈ₘ A := by
  rw [tag_cases]
  refine ⟨?_,fun h => .inl ⟨x,h,rfl⟩⟩
  rintro (⟨y,hy,h⟩|⟨_,_,h⟩)
  · exact (op_inj h).2.symm ▸ hy
  · exact (succ_ne_zero _ (op_inj h).1.symm).elim

theorem tag_ne {x y : M} : op ∅ₘ x ≠ op (num 1) y :=
  fun h => succ_ne_zero _ (op_inj h).1.symm

theorem sum_finite (a : KFin A) (b : KFin B) : KFin (tagged A B) := by
  have s (x : M) : KFin (pair x x) := by
    apply k_empty.add (x:=x)
    intro y
    rw [pair_spec,or_iff_right (zero y),or_self]
  apply ((s ∅ₘ).product a).cup ((s (num 1)).product b)
  intro x
  rw [tagged,join_spec]
  constructor
  · rintro ⟨_,h,l⟩
    rcases pair_spec.mp h with rfl|rfl
    · exact .inl l
    · exact .inr l
  · rintro (l|l)
    · exact ⟨_,pair_spec.mpr (.inl rfl),l⟩
    · exact ⟨_,pair_spec.mpr (.inr rfl),l⟩

def MapTags (f g x y : M) :=
  (∃ a b, IsOP ∅ₘ a x ∧ edge f a b ∧ IsOP ∅ₘ b y) ∨
  (∃ a b, IsOP (num 1) a x ∧ edge g a b ∧ IsOP (num 1) b y)

theorem map_tags_unique (u : Functional f) (v : Functional g)
    (l : MapTags f g x y) (r : MapTags f g x z) : y = z := by
  rcases l with ⟨_,_,a,b,c⟩|⟨_,_,a,b,c⟩ <;> rcases r with ⟨_,_,d,e,w⟩|⟨_,_,d,e,w⟩ <;>
    have k := (op_spec.mp a).symm.trans (op_spec.mp d)
  · obtain rfl := (op_inj k).2
    rw [op_spec.mp c,op_spec.mp w,u _ _ _ b e]
  · exact (tag_ne k).elim
  · exact (tag_ne k.symm).elim
  · obtain rfl := (op_inj k).2
    rw [op_spec.mp c,op_spec.mp w,v _ _ _ b e]

theorem add_le (l : Embeds A B) (r : Embeds C D) : Embeds (tagged A C) (tagged B D) := by
  obtain ⟨f,u,i⟩ := l
  obtain ⟨g,v,j⟩ := r
  have t (x : M) (hx : x ∈ₘ tagged A C) : ∃ y, y ∈ₘ tagged B D ∧ MapTags f g x y := by
    rcases tag_cases.mp hx with ⟨_,p,rfl⟩|⟨_,p,rfl⟩
    · obtain ⟨_,e⟩ := u.2.1 _ p
      exact ⟨_,left_tag.mpr (u.val e).2,.inl ⟨_,_,op_spec.mpr rfl,e,op_spec.mpr rfl⟩⟩
    · obtain ⟨_,e⟩ := v.2.1 _ p
      exact ⟨_,tag_right.mpr (v.val e).2,.inr ⟨_,_,op_spec.mpr rfl,e,op_spec.mpr rfl⟩⟩
  obtain ⟨_,a,k⟩ := graph_of (MapTags f g) (by iu884_formula) t
    (fun _ _ _ _ => map_tags_unique u.2.2 v.2.2)
  refine ⟨_,a,?_⟩
  intro x y z p q
  rcases ((k _ _).mp p).2 with ⟨_,_,a,b,c⟩|⟨_,_,a,b,c⟩ <;>
    rcases ((k _ _).mp q).2 with ⟨_,_,d,e,w⟩|⟨_,_,d,e,w⟩ <;>
    have h := (op_spec.mp c).symm.trans (op_spec.mp w)
  · obtain rfl := (op_inj h).2
    rw [op_spec.mp a,op_spec.mp d,i _ _ _ b e]
  · exact (tag_ne h).elim
  · exact (tag_ne h.symm).elim
  · obtain rfl := (op_inj h).2
    rw [op_spec.mp a,op_spec.mp d,j _ _ _ b e]

theorem add_cancel (a : KFin A) (b : KFin B)
    (v : Embeds (tagged A B) (tagged A C)) : Embeds B C := by
  rcases compare_finite b C with h|⟨f,h⟩
  · exact h
  have t : Injection f C B := h
  obtain ⟨P,p,e⟩ := t.image (sub_self C)
  obtain ⟨_,w⟩ := t.restrict (sub_self C) e
  have u : Sub (tagged A P) (tagged A B) := by
    intro x hx
    rcases tag_cases.mp hx with ⟨_,z,rfl⟩|⟨_,z,rfl⟩
    · exact left_tag.mpr z
    · exact tag_right.mpr (p _ z)
  have d := onto_subset (sum_finite a b) u (v.trans (add_le (self_emb _) w.emb))
  have s : Sub B P := by
    intro x hx
    have y : op (num 1) x ∈ₘ tagged A B := tag_right.mpr hx
    rw [d] at y
    exact tag_right.mp y
  exact (sub_emb s).trans w.emb_rev

def Untag (A B x y : M) := (y ∈ₘ A ∧ IsOP ∅ₘ y x) ∨ (y ∈ₘ B ∧ IsOP (num 1) y x)

theorem sum_eq (d : DisjointSum X A B) : ∃ g, Bijection g (tagged A B) X := by
  have t (x : M) (hx : x ∈ₘ tagged A B) : ∃ y, y ∈ₘ X ∧ Untag A B x y := by
    rcases tag_cases.mp hx with ⟨_,z,rfl⟩|⟨_,z,rfl⟩
    · exact ⟨_,(d.1 _).mpr (.inl z),.inl ⟨z,op_spec.mpr rfl⟩⟩
    · exact ⟨_,(d.1 _).mpr (.inr z),.inr ⟨z,op_spec.mpr rfl⟩⟩
  have u (x : M) (_ : x ∈ₘ tagged A B) (y z : M) (l : Untag A B x y) (r : Untag A B x z) :
      y = z := by
    rcases l with ⟨_,i⟩|⟨_,i⟩ <;> rcases r with ⟨_,j⟩|⟨_,j⟩ <;>
      exact (op_inj ((op_spec.mp i).symm.trans (op_spec.mp j))).2
  obtain ⟨_,b,w⟩ := graph_of (Untag A B) (by iu884_formula) t u
  refine ⟨_,b,?_,?_⟩
  · intro x y z p q
    rcases ((w _ _).mp p).2 with ⟨r,i⟩|⟨r,i⟩ <;> rcases ((w _ _).mp q).2 with ⟨s,j⟩|⟨s,j⟩
    · exact (op_spec.mp i).trans (op_spec.mp j).symm
    · exact (d.2 _ r s).elim
    · exact (d.2 _ s r).elim
    · exact (op_spec.mp i).trans (op_spec.mp j).symm
  · intro x hx
    rcases (d.1 _).mp hx with l|l
    · exact ⟨_,(w _ _).mpr ⟨left_tag.mpr l,.inl ⟨l,op_spec.mpr rfl⟩⟩⟩
    · exact ⟨_,(w _ _).mpr ⟨tag_right.mpr l,.inr ⟨l,op_spec.mpr rfl⟩⟩⟩

theorem add_l (A B : M) : Embeds A (tagged A B) := by
  obtain ⟨_,l,k⟩ := graph_of (a:=A) (b:=tagged A B) (IsOP ∅ₘ) (by iu884_formula)
    (fun _ e => ⟨_,left_tag.mpr e,op_spec.mpr rfl⟩)
    (fun _ _ _ _ p q => (op_spec.mp p).trans (op_spec.mp q).symm)
  exact ⟨_,l,fun _ _ _ p q => (op_inj ((op_spec.mp ((k _ _).mp p).2).symm.trans
      (op_spec.mp ((k _ _).mp q).2))).2⟩
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Arithmetic -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G sign Z H I q l : M}

def Rot (x y : M) :=
  (∃ i t, IsOP ∅ₘ i t ∧ IsOP ∅ₘ t x ∧ IsOP ∅ₘ i y) ∨
  (∃ i t, IsOP (num 1) i t ∧ IsOP ∅ₘ t x ∧ IsOP (num 1) t y) ∨
  (∃ i t, IsOP (num 1) i x ∧ IsOP ∅ₘ i t ∧ IsOP (num 1) t y)

theorem rot_iff : Rot x y ↔
    (∃ i, x = op ∅ₘ (op ∅ₘ i) ∧ y = op ∅ₘ i) ∨
    (∃ i, x = op ∅ₘ (op (num 1) i) ∧ y = op (num 1) (op (num 1) i)) ∨
    (∃ i, x = op (num 1) i ∧ y = op (num 1) (op ∅ₘ i)) := by
  constructor
  · unfold Rot
    simp only [op_spec]
    rintro (⟨i,_,rfl,rfl,rfl⟩|⟨i,_,rfl,rfl,rfl⟩|⟨i,_,rfl,rfl,rfl⟩)
    · exact .inl ⟨_,rfl,rfl⟩
    · exact .inr (.inl ⟨_,rfl,rfl⟩)
    · exact .inr (.inr ⟨_,rfl,rfl⟩)
  · rintro (⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩)
    · exact .inl ⟨_,_,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩
    · exact .inr (.inl ⟨_,_,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩)
    · exact .inr (.inr ⟨_,_,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩)

theorem op_eq : op x y = op z w ↔ x = z ∧ y = w := ⟨op_inj,by rintro ⟨rfl,rfl⟩;rfl⟩

theorem rotate (A B C : M) : Embeds (tagged (tagged A B) C) (tagged A (tagged C B)) := by
  have t (x : M) (hx : x ∈ₘ tagged (tagged A B) C) :
      ∃ y, y ∈ₘ tagged A (tagged C B) ∧ Rot x y := by
    rcases tag_cases.mp hx with ⟨_,m,rfl⟩|⟨_,m,rfl⟩
    · rcases tag_cases.mp m with ⟨_,e,rfl⟩|⟨_,e,rfl⟩
      · exact ⟨_,left_tag.mpr e,rot_iff.mpr (.inl ⟨_,rfl,rfl⟩)⟩
      · exact ⟨_,tag_right.mpr (tag_right.mpr e),rot_iff.mpr (.inr (.inl ⟨_,rfl,rfl⟩))⟩
    · exact ⟨_,tag_right.mpr (left_tag.mpr m),rot_iff.mpr (.inr (.inr ⟨_,rfl,rfl⟩))⟩
  have u (x : M) (_ : x ∈ₘ tagged (tagged A B) C) (y z : M) (p : Rot x y) (q : Rot x z) :
      y = z := by
    rcases rot_iff.mp p with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;>
      rcases rot_iff.mp q with ⟨_,e,rfl⟩|⟨_,e,rfl⟩|⟨_,e,rfl⟩ <;>
      simp only [op_eq,true_and,eq_self, (show (num 1 : M) ≠ ∅ₘ from succ_ne_zero _),
        (show (∅ₘ : M) ≠ num 1 from Ne.symm (succ_ne_zero _)),false_and] at e ⊢ <;> exact e
  obtain ⟨_,a,h⟩ := graph_of Rot (by iu884_formula) t u
  refine ⟨_,a,?_⟩
  intro x y z p q
  have m := rot_iff.mp ((h _ _).mp p).2
  have l := rot_iff.mp ((h _ _).mp q).2
  rcases m with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;>
    rcases l with ⟨_,rfl,e⟩|⟨_,rfl,e⟩|⟨_,rfl,e⟩ <;>
    simp only [op_eq,true_and,eq_self, (show (num 1 : M) ≠ ∅ₘ from succ_ne_zero _),
        (show (∅ₘ : M) ≠ num 1 from Ne.symm (succ_ne_zero _)),false_and] at e ⊢ <;> exact e

theorem cancel_estimate (x : KFin X) (u : Cancels X Y A B) (v : Cancels X Y C D) :
    Embeds A (tagged C B) := by
  obtain ⟨L,R,_,m,n,l⟩ := u
  obtain ⟨P,Q,_,m',n',l'⟩ := v
  obtain ⟨_,e⟩ := sum_eq m
  obtain ⟨_,e'⟩ := sum_eq m'
  obtain ⟨_,d⟩ := sum_eq n
  obtain ⟨_,d'⟩ := sum_eq n'
  have t : Embeds P (tagged L B) := l'.emb.trans ((add_l _ _).trans
    (d'.emb.trans (d.emb_rev.trans (add_le l.emb_rev (self_emb _)))))
  exact add_cancel (k_subset x (fun _ h => (m.1 _).mpr (.inl h)))
    (k_subset x (fun _ h => (m.1 _).mpr (.inr h)))
    (e.emb.trans (e'.emb_rev.trans ((add_le t (self_emb _)).trans (rotate _ _ _))))

theorem zero_drop (A : M) : Embeds (tagged A ∅ₘ) A := by
  obtain ⟨_,k⟩ := sum_eq (X:=A) (A:=A) (B:=∅ₘ)
    ⟨fun i => (or_iff_left (zero i)).symm,fun _ _ => zero _⟩
  exact k.emb

theorem center_estimate (x : KFin X) (u : Cancels X Y A B) (v : Cancels X Y C ∅ₘ) :
    Embeds C A := (cancel_estimate x v u).trans (zero_drop _)

def SwapHead (x y : M) := ∃ i j k a b, IsOP j k a ∧ IsOP i a x ∧ IsOP i k b ∧ IsOP j b y
theorem swap_head_uniq (p : SwapHead x y) (q : SwapHead x z) : y = z := by
  obtain ⟨_,_,_,_,_,a,b,c,d⟩ := p
  obtain ⟨_,_,_,_,_,e,f,g,h⟩ := q
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp b).symm.trans (op_spec.mp f))
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp a).symm.trans (op_spec.mp e))
  rw [op_spec.mp d,op_spec.mp c,op_spec.mp h,op_spec.mp g]

omit [ZF M] in
theorem swap_head_rev (p : SwapHead x y) : SwapHead y x := by
  obtain ⟨_,_,_,_,_,a,b,c,d⟩ := p
  exact ⟨_,_,_,_,_,c,d,a,b⟩

theorem distribute (A B C : M) :
    ∃ g, Bijection g (prod A (tagged B C)) (tagged (prod A B) (prod A C)) := by
  have t (x : M) (hx : x ∈ₘ prod A (tagged B C)) :
      ∃ y, y ∈ₘ tagged (prod A B) (prod A C) ∧ SwapHead x y := by
    obtain ⟨_,_,a,b,rfl⟩ := prod_elim hx
    rcases tag_cases.mp b with ⟨_,l,rfl⟩|⟨_,l,rfl⟩
    · exact ⟨_,left_tag.mpr (op_mem.mpr ⟨a,l⟩),_,_,_,_,_,op_spec.mpr rfl,
        op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩
    · exact ⟨_,tag_right.mpr (op_mem.mpr ⟨a,l⟩),_,_,_,_,_,op_spec.mpr rfl,
        op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩
  obtain ⟨_,a,h⟩ := graph_of SwapHead (by iu884_formula) t (fun _ _ _ _ => swap_head_uniq)
  refine ⟨_,a,fun _ _ _ p q => swap_head_uniq (swap_head_rev ((h _ _).mp p).2)
    (swap_head_rev ((h _ _).mp q).2),?_⟩
  intro y hy
  rcases tag_cases.mp hy with ⟨_,l,rfl⟩|⟨_,l,rfl⟩ <;> obtain ⟨_,_,r,s,rfl⟩ := prod_elim l
  · exact ⟨_,(h _ _).mpr ⟨op_mem.mpr ⟨r,left_tag.mpr s⟩,_,_,_,_,_,op_spec.mpr rfl,
      op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩⟩
  · exact ⟨_,(h _ _).mpr ⟨op_mem.mpr ⟨r,tag_right.mpr s⟩,_,_,_,_,_,op_spec.mpr rfl,
      op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩⟩
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Scale -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G sign Z H I q l : M}

theorem prod_flip (A B : M) : Embeds (prod A B) (prod B A) := by
  let p := fun (x y : M) => ∃ i j, IsOP i j x ∧ IsOP j i y
  have t (x : M) (hx : x ∈ₘ prod A B) : ∃ y, y ∈ₘ prod B A ∧ p x y := by
    obtain ⟨_,_,a,b,rfl⟩ := prod_elim hx
    exact ⟨_,op_mem.mpr ⟨b,a⟩,_,_,op_spec.mpr rfl,op_spec.mpr rfl⟩
  have u (x y z : M) (l : p x y) (r : p x z) : y = z := by
    obtain ⟨_,_,a,b⟩ := l
    obtain ⟨_,_,c,d⟩ := r
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp a).symm.trans (op_spec.mp c))
    exact (op_spec.mp b).trans (op_spec.mp d).symm
  have v (x y : M) (l : p x y) : p y x := by
    obtain ⟨_,_,a,b⟩ := l
    exact ⟨_,_,b,a⟩
  obtain ⟨_,a,w⟩ := graph_of p (by iu884_formula) t (fun x _ => u x)
  exact ⟨_,a,fun _ _ _ l r => u _ _ _ (v _ _ ((w _ _).mp l).2) (v _ _ ((w _ _).mp r).2)⟩

theorem group_prod (A B C : M) : Embeds (prod A (prod B C)) (prod (prod A B) C) := by
  obtain ⟨_,a⟩ := reassoc A B C
  exact a.emb_rev

theorem ungroup_prod (A B C : M) : Embeds (prod (prod A B) C) (prod A (prod B C)) := by
  obtain ⟨_,a⟩ := reassoc A B C
  exact a.emb

theorem commute_prod (A B C : M) : Embeds (prod A (prod B C)) (prod B (prod A C)) :=
  (group_prod _ _ _).trans (((prod_flip _ _).mul (self_emb _)).trans (ungroup_prod _ _ _))

theorem double_num (s : ℕ) : edge (dbl M) (num s) (num (s+s)) := by
  induction s with
  | zero => exact twice_graph.2.1
  | succ n ih =>
    rw [show n.succ + n.succ = (n+n)+1+1 by omega]
    exact twice_graph.2.2 _ _ ih

def PackBit (x y : M) := ∃ i j t, IsOP i j x ∧ edge (dbl M) i t ∧
  ((j = ∅ₘ ∧ y = t) ∨ (j = num 1 ∧ IsSucc t y))

theorem twice_num (s : ℕ) : Embeds (prod (num s) (num 2)) (num (s+s) : M) := by
  have t (x : M) (hx : x ∈ₘ prod (num s) (num 2)) : ∃ y, y ∈ₘ num (s+s) ∧ PackBit x y := by
    obtain ⟨_,j,a,b,rfl⟩ := prod_elim hx
    obtain ⟨i,rfl⟩ := num_cases _ a
    rcases (mem_succ (num 1) j).mp b with l|rfl
    · have e := ((mem_succ ∅ₘ j).mp l).resolve_left (zero _)
      exact ⟨_,num_lt (i:=i.val+i.val) (by omega),_,_,_,op_spec.mpr rfl,
        double_num _,.inl ⟨e,rfl⟩⟩
    · exact ⟨_,num_lt (i:=i.val+i.val+1) (by omega),_,_,_,op_spec.mpr rfl,
        double_num _,.inr ⟨rfl,mem_succ _⟩⟩
  have u (x : M) (_ : x ∈ₘ prod (num s) (num 2)) (y z : M)
      (l : PackBit x y) (r : PackBit x z) : y = z := by
    obtain ⟨_,_,_,a,b,c⟩ := l
    obtain ⟨_,_,_,d,e,f⟩ := r
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp a).symm.trans (op_spec.mp d))
    obtain rfl := twice_graph.1.2.2 _ _ _ b e
    rcases c with ⟨i,j⟩|⟨i,j⟩ <;> rcases f with ⟨k,h⟩|⟨k,h⟩
    · exact j.trans h.symm
    · exact (succ_ne_zero _ (k.symm.trans i)).elim
    · exact (succ_ne_zero _ (i.symm.trans k)).elim
    · exact (succ_eq j).trans (succ_eq h).symm
  obtain ⟨_,m,w⟩ := graph_of PackBit (by iu884_formula) t u
  refine ⟨_,m,?_⟩
  intro x y z p q
  obtain ⟨_,_,_,a,b,c⟩ := ((w _ _).mp p).2
  obtain ⟨_,_,_,d,e,f⟩ := ((w _ _).mp q).2
  rw [op_spec.mp a,op_spec.mp d]
  rcases c with ⟨i,j⟩|⟨i,j⟩ <;> rcases f with ⟨k,h⟩|⟨k,h⟩
  · rw [i,k,twice_graph.inj.2 _ _ _ b ((h.symm.trans j) ▸ e)]
  · exact (twice_graph.odd e ((j.symm.trans (succ_eq h)) ▸ b)).elim
  · exact (twice_graph.odd b ((h.symm.trans (succ_eq j)) ▸ e)).elim
  · have t := succ_inj ((succ_eq h).symm.trans (succ_eq j))
    rw [i,k,twice_graph.inj.2 _ _ _ b (t ▸ e)]

theorem double_scale (s : ℕ) (A : M) :
    Embeds (prod (num s) (tagged A A)) (prod (num (s+s)) A) :=
  ((self_emb _).mul ((two_to_prod A).trans (prod_flip _ _))).trans
    ((group_prod _ _ _).trans ((twice_num s).mul (self_emb _)))

theorem scale_budget (D : M) :
    Embeds (prod (num 16) (Column.Budget D)) (prod (prod (num 64) (num 64)) D) :=
  (double_scale 16 (HalfBudget D)).trans
    ((double_scale 32 (prod (num 64) D)).trans (group_prod _ _ _))
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Energy -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G sign Z H I q l : M}

theorem reduced_table (hn : n ∈ₘ ωₘ) (hj : KFin J) (h : Permutes G J n g A)
    (a : Coefficients n A U C) (l : MapOn g (prod J (power n)) (power n))
    (w : Matching U C f) (d : FourierTable g J n A P N) :
    ∃ X Y, Reduced G U C f X Y ∧
      Embeds (prod (power n) P) (tagged X (prod (power n) N)) ∧
      (Y = ∅ₘ → Embeds X (prod (power n) P)) := by
  obtain ⟨V,_,_,_,Q,_,_,_,_,_,_,_,_,t,s,_,m,o,b,e,j⟩ := d
  obtain ⟨X,Y,z,r⟩ := reduce_pairs h a w (reindex hn h a l t s)
  have i := (k_nat _ hn).power
  have kv : KFin V := k_subset (i.product ((hj.product hj).product (i.product (i.product i))))
    (fun _ u => ((t.1 _).mp u).1)
  have k : KFin Q := k_subset (i.product kv) (fun _ u => ((s.1 _).mp u).1)
  have v := cancel_estimate k ⟨_,_,_,m,o,b⟩ z
  refine ⟨_,_,r,((self_emb _).mul e.emb_rev).trans
    (v.trans (add_le (self_emb _) ((self_emb _).mul j.emb))),?_⟩
  rintro rfl
  exact (center_estimate k ⟨_,_,_,m,o,b⟩ z).trans ((self_emb _).mul e.emb)

theorem scaled_estimate (h : Embeds (prod W P) (tagged X (prod W N)))
    (l : Embeds (prod (num 16) X) (prod W T)) (k : KFin W)
    (p : KFin P) (w : ∃ i, i ∈ₘ W) :
    Embeds (prod (num 16) P) (tagged T (prod (num 16) N)) := by
  obtain ⟨_,d⟩ := distribute (num 16) X (prod W N)
  obtain ⟨_,e⟩ := distribute W T (prod (num 16) N)
  have v := (commute_prod W (num 16) P).trans (((self_emb _).mul h).trans
    (d.emb.trans ((add_le l (commute_prod _ _ _)).trans e.emb_rev)))
  exact cancel_right ((k_nat _ (num_nat 16)).product p) k w
    ((prod_flip _ _).trans (v.trans (prod_flip _ _)))

/-- Contraction of the signed moment of the actual moved event. Every
coefficient enumeration, matching and finite-sum comparison is a set in M. -/
theorem event_energy (hf : Bijection H (prod I ωₘ) ωₘ) (h : Columns H p R)
    (hm : m ∈ₘ ωₘ) (hn : n ∈ₘ ωₘ) (v : Covers p m n) (a : FiniteAction p n g)
    (l : ∀ x, x ∈ₘ A ↔ x ∈ₘ power n ∧ Cyl m D x)
    (t : Moments g (num 64) (power n) A T P N B) :
    Embeds (prod (num 16) P) (tagged T (prod (num 16) N)) := by
  obtain ⟨U,C,u,o⟩ := coefficients_exist hn A
  obtain ⟨f,w,s,e⟩ := match_coefficients hn o l u
  obtain ⟨S,sign,Z,c,r,r'⟩ := count_terms hn o u s e
  obtain ⟨Q,F,W,tok,norm,out,_,_,_,b⟩ := internal_column_contraction hf h r.1 r.2.1
  have j : KFin (num 64 : M) := k_nat _ (num_nat _)
  have k := (k_nat _ hn).power
  obtain ⟨g',a'⟩ := stationary_exists (num 64) (power n)
  obtain ⟨G',q',i⟩ := fixed_event a' A
  obtain ⟨_,_,d',_,m'⟩ := reduced_table hn j q' o a'.1 w (centered_parseval hn a' a.1 t.1)
  have lower := (fixed_bound q' o i r norm d').trans (m' (no_fixed_minus o i r d'))
  obtain ⟨G,q⟩ := perm_family h.1 hm v
  have per := perm_event h.1 hm v a l q
  obtain ⟨_,_,d,m'',_⟩ := reduced_table hn j per o a.1 w
    (table_parseval hn a.1.2.2 t.2.1 t.2.2.1)
  have upper := (moved_bound h.1 hm q o per r r' tok out d).trans b
  have kp : KFin P := k_subset ((j.product j).product (k.product (k.product k)))
    (fun _ z => ((t.2.1 _).mp z).1)
  exact scaled_estimate m'' (((self_emb _).mul upper).trans ((scale_budget F).trans lower))
    k kp ⟨_,power_spec.mpr (empty_sub _)⟩

theorem event_variance (hf : Bijection H (prod I ωₘ) ωₘ) (h : Columns H p R)
    (hm : m ∈ₘ ωₘ) (D : M) :
    ∃ n g A T P N B, n ∈ₘ ωₘ ∧ Covers p m n ∧ FiniteAction p n g ∧
      (∀ x, x ∈ₘ A ↔ x ∈ₘ power n ∧ Cyl m D x) ∧
      Moments g (num 64) (power n) A T P N B ∧
      Embeds (prod (num 16) T) (tagged T (prod (num 16) B)) := by
  obtain ⟨_,_,_,_,_,_,_,hn,v,a,l,t,k⟩ := moment_window h.1 hm D
  exact ⟨_,_,_,_,_,_,_,hn,v,a,l,t,k (event_energy hf h hm hn v a l t)⟩
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Variance -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G sign Z H I q l : M}

def Factor (M : Type u) [lang.Structure M] [ZF M] :=
  prod (num 16 : M) (prod (num 2) (num 2))

theorem bound_center (h : KFin T) (t : Embeds (prod (num 16) T) (tagged T (prod (num 16) B))) :
    Embeds T (prod (num 16) B) := by
  have r : Sub (num 2 : M) (num 16) :=
    nat_trans _ (num_nat 16) _ (num_lt (by decide : 2 < 16))
  exact add_cancel h h ((two_to_prod T).trans ((prod_flip _ _).trans
    (((sub_emb r).mul (self_emb _)).trans t)))

theorem paired_weight (a : Embeds W (prod (num 2) X)) :
    Embeds (prod W W) (prod (prod (num 2) (num 2)) (prod X X)) :=
  (a.mul a).trans ((ungroup_prod _ _ _).trans
    (((self_emb _).mul (commute_prod _ _ _)).trans (group_prod _ _ _)))

theorem variance_small (j : KFin J) (o : ∃ i, i ∈ₘ J) (w : KFin W)
    (ne : ∃ i, i ∈ₘ W) (s : Sub X W) (t : Sub Y W)
    (l : ∀ x, x ∈ₘ W → x ∈ₘ X ∨ x ∈ₘ Y) (e : Embeds X Y)
    (p : Sub (prod J (prod X (prod Y Y))) T)
    (b : Sub B (prod J (prod Z (prod W W)))) (kt : KFin T)
    (v : Embeds (prod (num 16) T) (tagged T (prod (num 16) B))) :
    Embeds X (prod (Factor M) Z) := by
  have ly : Embeds W (prod (num 2) Y) :=
    (two_bound l e (self_emb _)).trans ((two_to_prod _).trans (prod_flip _ _))
  have r := (sub_emb p).trans ((bound_center kt v).trans
    (((self_emb _).mul (sub_emb b)).trans (commute_prod _ _ _)))
  have a := k_subset w s
  have k := k_subset w t
  have d := cancel_right (a.product (k.product k)) j o
    ((prod_flip _ _).trans (r.trans (prod_flip _ _)))
  obtain ⟨i,hi⟩ := ne
  have ld := ly
  obtain ⟨f,g,_⟩ := ld
  obtain ⟨_,m⟩ := g.2.1 _ hi
  obtain ⟨_,y,_,hy,_⟩ := prod_elim (g.val m).2
  have upper := d.trans (((self_emb _).mul ((self_emb _).mul (paired_weight ly))).trans
    (((self_emb _).mul (commute_prod _ _ _)).trans
      ((group_prod _ _ _).trans (group_prod _ _ _))))
  exact cancel_right a (k.product k) ⟨_,op_mem.mpr ⟨hy,hy⟩⟩ upper

theorem moment_sub (h : MapOn g (prod J W) W)
    (t : Table g J W (fun x y z _ _ => Centered A x y z) T)
    (s : Sub X W) (l : Sub Y W) (v : ∀ x y, x ∈ₘ X → y ∈ₘ Y → Diff A x y) :
    Sub (prod (prod J J) (prod X (prod Y Y))) T := by
  intro p hp
  obtain ⟨_,_,a,b,rfl⟩ := prod_elim hp
  obtain ⟨_,_,i,j,rfl⟩ := prod_elim a
  obtain ⟨_,_,x,q,rfl⟩ := prod_elim b
  obtain ⟨_,_,y,z,rfl⟩ := prod_elim q
  obtain ⟨_,u⟩ := h.2.1 _ (op_mem.mpr ⟨i,s _ x⟩)
  obtain ⟨_,w⟩ := h.2.1 _ (op_mem.mpr ⟨j,s _ x⟩)
  exact (t _).mpr ⟨op_mem.mpr ⟨op_mem.mpr ⟨i,j⟩,op_mem.mpr
    ⟨s _ x,op_mem.mpr ⟨l _ y,l _ z⟩⟩⟩,_,_,_,_,_,
    wide_diag.mp (wide_frame.mpr ⟨_,_,rfl,u,w⟩),v _ _ x y,v _ _ x z⟩

theorem small_side (h : MapOn g (prod J W) W) (j : KFin J) (o : ∃ i, i ∈ₘ J)
    (w : KFin W) (ne : ∃ i, i ∈ₘ W) (s : Sub A W) (l : Rest A W Y)
    (t : Moments g J W A T P N B) (b : Sub B (prod (prod J J) (prod Z (prod W W))))
    (v : Embeds (prod (num 16) T) (tagged T (prod (num 16) B))) :
    Embeds A (prod (Factor M) Z) ∨ Embeds Y (prod (Factor M) Z) := by
  have a : Sub Y W := fun _ u => ((l _).mp u).1
  have c (x : M) (hx : x ∈ₘ W) : x ∈ₘ A ∨ x ∈ₘ Y :=
    or_iff_not_imp_left.mpr fun r => (l _).mpr ⟨hx,r⟩
  have kt : KFin T := k_subset ((j.product j).product (w.product (w.product w)))
    (fun _ e => ((t.1 _).mp e).1)
  obtain ⟨i,hi⟩ := o
  have ij : ∃ x, x ∈ₘ prod J J := ⟨_,op_mem.mpr ⟨hi,hi⟩⟩
  rcases compare_finite (k_subset w s) Y with e|e
  · exact .inl (variance_small (j.product j) ij w ne s a c e
      (moment_sub h t.1 s a (fun _ _ u r z => ((l _).mp r).2 (z.mp u))) b kt v)
  · exact .inr (variance_small (j.product j) ij w ne a s (fun _ u => (c _ u).symm) e
      (moment_sub h t.1 a s (fun _ _ r u z => ((l _).mp r).2 (z.mpr u))) b kt v)
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Error -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G sign Z H I q l K : M}

theorem bound_errors (h : Moves p R) (hn : n ∈ₘ ωₘ) (v : Covers p m n)
    (a : FiniteAction p n g) (b : ∀ x, x ∈ₘ A ↔ x ∈ₘ power n ∧ Cyl m D x)
    (inv : ∀ x y, x ∈ₘ K → y ∈ₘ K → edge R x y → (Cyl m D x ↔ Cyl m D y))
    (hk : k ∈ₘ ωₘ) (d : OuterAbove ωₘ (Failure p K (num 64)) (num 1) k)
    (t : Table g (num 64) (power n) (fun x _ _ u v => Error A x u v) B) :
    ∃ Z, Embeds (prod k Z) (power n) ∧
      Sub B (prod (prod (num 64) (num 64)) (prod Z (prod (power n) (power n)))) := by
  obtain ⟨U,_,q,y⟩ := d
  obtain ⟨Z,c,w⟩ := (forced_iff hk).mp y _ hn
  have err (j x u : M) (i : j ∈ₘ num 64) (s : x ∈ₘ power n)
      (e : edge g (op j x) u) (l : Diff A x u) : x ∈ₘ Z := by
    obtain ⟨r,o⟩ := h.1.2.1 _ i
    refine (c _).mpr ⟨s,?_⟩
    intro z hz f
    have cap_eq : cap z n = x := by
      apply ZF.ext
      intro b
      rw [mem_cap]
      exact ⟨fun a => (f _ a.2).mpr a.1,fun a =>
        ⟨(f _ (power_spec.mp s _ a)).mp a,power_spec.mp s _ a⟩⟩
    have bad : Bad g A j (cap z n) := by
      rw [cap_eq]
      exact ⟨_,_,op_spec.mpr rfl,e,l⟩
    apply q _ hz
    rcases bad_cover h v a o b inv hz bad with z|⟨_,t,m,w⟩
    · exact .inl z
    · exact .inr ⟨_,_,_,i,o,t,m,w⟩
  refine ⟨Z,w.trans (unit_left _),?_⟩
  intro i hi
  obtain ⟨l,_,_,_,_,_,f,e⟩ := (t _).mp hi
  obtain ⟨_,_,rfl,r,s⟩ := wide_frame.mp (wide_diag.mpr f)
  obtain ⟨z,u⟩ := op_mem.mp l
  obtain ⟨x,yz⟩ := op_mem.mp u
  refine op_mem.mpr ⟨z,op_mem.mpr ⟨?_,yz⟩⟩
  exact e.elim (err _ _ _ (op_mem.mp z).1 x r) (err _ _ _ (op_mem.mp z).2 x s)

theorem reserve (hk : k ∈ₘ ωₘ) : ∃ q, q ∈ₘ ωₘ ∧ Sub k q ∧ Embeds (prod k (Factor M)) q := by
  have b : KFin (num 2 : M) := k_nat _ (num_nat 2)
  have a : KFin (Factor M) := (k_nat _ (num_nat 16)).product (b.product b)
  obtain ⟨i,_,hi,w⟩ := finite_iff.mp ((k_nat _ hk).product a)
  obtain ⟨_,h,l,r⟩ := common_bound hk hi
  exact ⟨_,h,l,w.emb_rev.trans (sub_emb r)⟩

theorem small_event (hf : Bijection H (prod I ωₘ) ωₘ) (h : Columns H p R)
    (_hk : k ∈ₘ ωₘ) (hq : q ∈ₘ ωₘ) (r : Embeds (prod k (Factor M)) q)
    (d : OuterAbove ωₘ (Failure p K (num 64)) (num 1) q)
    (hm : m ∈ₘ ωₘ)
    (inv : ∀ x y, x ∈ₘ K → y ∈ₘ K → edge R x y → (Cyl m D x ↔ Cyl m D y)) :
    ∃ n A Y, n ∈ₘ ωₘ ∧ Sub m n ∧
      (∀ x, x ∈ₘ A ↔ x ∈ₘ power n ∧ Cyl m D x) ∧ Rest A (power n) Y ∧
      (Embeds (prod k A) (power n) ∨ Embeds (prod k Y) (power n)) := by
  obtain ⟨n,g,A,T,P,N,B,hn,v,a,b,t,e⟩ := event_variance hf h hm D
  obtain ⟨Z,z,s⟩ := bound_errors h.1 hn v a b inv hq d t.2.2.2
  obtain ⟨Y,w⟩ := separation (power n) (fun x => ¬ x ∈ₘ A) (by iu884_formula)
  have u := small_side a.1 (k_nat _ (num_nat 64)) ⟨_,num_lt (by decide : 0 < 64)⟩
    (k_nat _ hn).power ⟨_,power_spec.mpr (empty_sub _)⟩ (fun _ m => ((b _).mp m).1) w t s e
  have cost (X : M) (l : Embeds X (prod (Factor M) Z)) : Embeds (prod k X) (power n) :=
    ((self_emb k).mul l).trans ((group_prod _ _ _).trans ((r.mul (self_emb _)).trans z))
  exact ⟨_,_,_,hn,v.1,b,w,u.imp (cost _) (cost _)⟩
end
end InvariantsUniversality.Internal884.Walsh

/-! ## Comparison -/

namespace InvariantsUniversality.Internal884.Walsh
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G sign Z H I q l K : M}

theorem padded_cost (l : Sub n m) (s : Sub A (power n))
    (v : Embeds (prod q A) (power n)) :
    ∃ L, (∀ x, x ∈ₘ power m → Cyl n A x → x ∈ₘ L) ∧ Embeds (prod q L) (power m) := by
  obtain ⟨C,r⟩ := separation m (fun i => ¬i ∈ₘ n) (by iu884_formula)
  obtain ⟨g,w,e⟩ := word_product l r
  have a : Sub (prod A (power C)) (prod (power n) (power C)) := by
    intro i hi
    obtain ⟨_,_,hx,hy,rfl⟩ := prod_elim hi
    exact op_mem.mpr ⟨s _ hx,hy⟩
  obtain ⟨L,_,t⟩ := w.inj.image a
  obtain ⟨_,b⟩ := w.inj.restrict a t
  refine ⟨L,?_,((self_emb _).mul b.emb_rev).trans ((group_prod _ _ _).trans
    ((v.mul (self_emb _)).trans w.emb))⟩
  intro x hx u
  obtain ⟨z,j⟩ := w.2.2 _ hx
  obtain ⟨_,_,o,p⟩ := e _ _ j
  have d := (w.1.val j).1
  rw [op_spec.mp o] at d
  obtain ⟨h,k⟩ := op_mem.mp d
  have y := (union_restriction r (power_spec.mp h) (power_spec.mp k) p).1
  have z' := ZF.ext (fun i => (y i).trans (mem_cap _ _ _).symm)
  apply (t _).mpr
  refine ⟨z,?_,j⟩
  rw [op_spec.mp o,z']
  exact op_mem.mpr ⟨cyl_iff.mp u,k⟩

theorem bounded_of_small (hk : k ∈ₘ ωₘ) (hq : q ∈ₘ ωₘ) (e : Embeds (prod k (num 2)) q)
    (hn : n ∈ₘ ωₘ) (s : Sub A (power n)) (v : Embeds (prod q A) (power n))
    (d : OuterAbove ωₘ (fun x => ¬x ∈ₘ K) (num 1) q)
    (P : M → Prop) (l : ∀ x, Tape x → ¬P x → x ∈ₘ K → Cyl n A x) :
    BoundedTests k P := by
  intro B L b f r inv
  obtain ⟨i,hi,w⟩ := bounded_bits f b
  obtain ⟨j,hj,t,u⟩ := common_bound hn hi
  obtain ⟨C,c⟩ := separation (power ωₘ) (Cyl B L) (by iu884_formula)
  refine pad_cost hj (sub_trans w u) r hk (U:=C)
    (fun _ hx z => (c _).mpr ⟨power_spec.mpr hx,z⟩) ?_
  intro D h z
  obtain ⟨U,_,g,y⟩ := d
  obtain ⟨F,p,o⟩ := (forced_iff hq).mp y j hj
  obtain ⟨E,q',a⟩ := padded_cost t s v
  refine two_cost hk e (k_subset (k_nat _ hj).power h)
    (a.trans (product_row _ _ _ (num_lt (by decide : 0 < 1)))) o ?_
  intro x hx
  by_cases j' : Cyl n A x
  · exact .inl (q' _ (h _ hx) j')
  refine .inr ((p _).mpr ⟨h _ hx,?_⟩)
  intro y hy ag
  refine g _ hy fun yk => j' ((cyl_same (ag.mono t)).mpr (l _ hy ?_ yk))
  apply inv _ hy
  refine ((c _).mp (z _ hy ⟨x,hx,?_⟩)).2
  intro i
  exact ⟨fun k => ⟨(ag _ (power_spec.mp (h _ hx) _ k)).mp k,power_spec.mp (h _ hx) _ k⟩,
    fun k => (ag _ k.2).mpr k.1⟩

theorem comparison (hf : Bijection H (prod I ωₘ) ωₘ) (h : Columns H p R)
    (hk : k ∈ₘ ωₘ) :
    ∃ d, d ∈ₘ ωₘ ∧ Sub k d ∧ ∀ K,
      OuterAbove ωₘ (fun z => ¬z ∈ₘ K) (num 1) d → FiniteComparison K R k := by
  obtain ⟨q,hq,s,e⟩ := twice_cost hk
  obtain ⟨r,hr,t,w⟩ := reserve hq
  obtain ⟨d,hd,u,l⟩ := finite_union_cost h.1 64 hr
  refine ⟨d,hd,sub_trans s (sub_trans t u),?_⟩
  intro K v m D hm _ inv
  obtain ⟨n,A,Y,hn,b,o,y,z⟩ := small_event hf h hq hr w (l K v) hm inv
  have g := outer_down v (sub_trans t u)
  have c (x : M) : cap x n ∈ₘ power n := power_spec.mpr fun _ i => ((mem_cap _ _ _).mp i).2
  rcases z with z|z
  · right
    refine bounded_of_small hk hq e hn (fun _ a => ((o _).mp a).1) z g _ ?_
    intro x _ a hx
    exact cyl_iff.mpr ((o _).mpr ⟨c x,(cyl_same ((cap_agree x n).mono b)).mp
      (Classical.byContradiction fun k => a ⟨hx,k⟩)⟩)
  · left
    refine bounded_of_small hk hq e hn (fun _ a => ((y _).mp a).1) z g _ ?_
    intro x _ a hx
    exact cyl_iff.mpr ((y _).mpr ⟨c x,fun d =>
      a ⟨hx,(cyl_same ((cap_agree x n).mono b)).mpr ((o _).mp d).2⟩⟩)

/-- The full column obligation of the original internal consumer, with
the same oracle traces, coordinate packing, graph and fair test budgets. -/
theorem column_comparison (M : Type u) [lang.Structure M] [ZF M] : ColumnComparison M := by
  intro I a H _ ha hf
  obtain ⟨p,R,h,b⟩ := Machine.degree_preserving_columns ha hf
  refine ⟨p,R,h.1,b,?_⟩
  intro k hk _
  obtain ⟨d,hd,t,s⟩ := comparison hf h hk
  exact ⟨d,hd,t,fun K _ _ => s K⟩
end
end InvariantsUniversality.Internal884.Walsh
