import IU611SharpHC

/-! Inversion and induction for the internal satisfaction tables. The
induction predicate is required to be a pure membership definition. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}
variable {u r : M.obj}

theorem filterTable (t : M.obj) {P : M.obj → M.obj → Prop} (d : DefRel M P) :
    ∃ u, M.sub u t ∧ ∀ p v, M.atPair u p v ↔ M.atPair t p v ∧ P p v := by
  obtain ⟨u,k⟩ := separate t (P:=fun y => ∃ p v, y = M.ordered p v ∧ P p v)
    (by repeat' first | apply two d | foStep)
  refine ⟨_,fun _ h => ((k _).mp h).1,fun p v => ?_⟩
  rw [Sets.atPair,k]
  constructor
  · rintro ⟨h,i,j,e,q⟩
    obtain ⟨rfl,rfl⟩ := orderedEq.mp e
    exact ⟨h,q⟩
  exact fun h => ⟨h.1,_,_,rfl,h.2⟩

theorem derivesStep (h : Step M a b t p v)
    (k : ∀ i j, M.atPair t i j → Derives M a b i j) : Derives M a b p v := by
  rcases h with h|⟨q,w,r,u,hw,hu,e⟩|⟨q,w,hw,e⟩
  · exact derivesAtom h
  · exact derivesImpl (k _ _ hw) (k _ _ hu) e
  exact derivesAll (k _ _ hw) e

theorem Derives.invert (h : Derives M a b p v) :
    ∃ u, Step M a b u p v ∧ ∀ i j, M.atPair u i j → Derives M a b i j := by
  obtain ⟨t,_,cl⟩ := h
  obtain ⟨u,su,eq⟩ := filterTable t (P:=Derives M a b)
    (by apply D.binary;apply D.derives <;> fo)
  have k (i j) (hi : M.atPair u i j) := ((eq _ _).mp hi).2
  obtain ⟨w,sw,m⟩ := filterTable t (P:=Step M a b u) (by apply D.binary;apply D.step <;> fo)
  have sub (i j) (l : M.atPair w i j) : M.atPair u i j := by
    obtain ⟨ht,e⟩ := (m _ _).mp l
    exact (eq _ _).mpr ⟨ht,derivesStep e k⟩
  have closed : ClosedIn M a b t w := by
    intro i j hi hj
    apply (m _ _).mpr
    refine ⟨hi,?_⟩
    rcases hj with h|⟨q,v,r,s,e,f,g⟩|⟨q,v,e,g⟩
    · exact .inl h
    · exact .inr (.inl ⟨_,_,_,_,sub _ _ e,sub _ _ f,g⟩)
    exact .inr (.inr ⟨_,_,sub _ _ e,g⟩)
  exact ⟨_,((m _ _).mp (cl _ sw closed)).2,k⟩

theorem Derives.induction {P : M.obj → M.obj → Prop} (h : Derives M a b p v) (d : DefRel M P)
    (step : ∀ t i j, Step M a b t i j → (∀ q w, M.atPair t q w → P q w) → P i j) : P p v := by
  obtain ⟨t,_,cl⟩ := h
  obtain ⟨u,sub,e⟩ := filterTable t d
  have k : ClosedIn M a b t u := fun i j hi hj =>
    (e i j).mpr ⟨hi,step _ _ _ hj (fun _ _ l => ((e _ _).mp l).2)⟩
  exact ((e _ _).mp (cl u sub k)).2

theorem Node.inj (h : Node M p a i j) (k : Node M p b x y) :
    a = b ∧ i = x ∧ j = y := by
  obtain ⟨_,rfl,rfl⟩ := h
  obtain ⟨_,rfl,e⟩ := k
  exact ⟨(orderedEq.mp e).1,orderedEq.mp (orderedEq.mp e).2⟩

theorem Node.ne (h : Node M p a i j) : p ≠ M.empty := by
  obtain ⟨u,_,rfl⟩ := h
  intro e
  have q : M.mem (M.singleton a) (M.ordered a u) := (z.pair_spec ..).mpr (.inl rfl)
  exact z.empty_spec _ (e ▸ q)

theorem Atom.tags (h : Atom M b p v) (k : Node M p a i j) : a = M.empty ∨ a = M.one := by
  rcases h with ⟨e,_⟩|⟨_,_,_,_,⟨l,_⟩|⟨l,_⟩⟩
  · exact (k.ne e).elim
  · exact .inl (k.inj l).1
  exact .inr (k.inj l).1

theorem Atom.unique (h : Atom M b p v) (k : Atom M b p w) : v = w := by
  rcases h with ⟨e,rfl⟩|⟨i,j,_,_,⟨l,g⟩|⟨l,g⟩⟩ <;>
    rcases k with ⟨f,rfl⟩|⟨i',j',_,_,⟨m,r⟩|⟨m,r⟩⟩
  · rfl
  · exact (m.ne e).elim
  · exact (m.ne e).elim
  · exact (l.ne f).elim
  · obtain ⟨_,rfl,rfl⟩ := l.inj m
    exact z.ext _ _ (fun s => (g s).trans (r s).symm)
  · exact (nonzero _ (m.inj l).1).elim
  · exact (l.ne f).elim
  · exact (nonzero _ (l.inj m).1).elim
  obtain ⟨_,rfl,rfl⟩ := l.inj m
  exact z.ext _ _ (fun s => (g s).trans (r s).symm)

end IU611.L
