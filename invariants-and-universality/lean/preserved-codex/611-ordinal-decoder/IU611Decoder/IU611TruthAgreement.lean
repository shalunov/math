import IU611InternalSyntax

/-! Agreement of the two internal satisfaction predicates on all inner
assignments. The two sets of assignments need not be equal. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable {N : Sets.{u}} [zm : ZF M] [zn : ZF N] {j : Inclusion N M}
variable {a b c d i n p q r s t v w x y : N.obj}
variable {A B C F G I K P Q R S T V W X Y : M.obj}

def Corresponds (j : Inclusion N M) (a b : N.obj) (P V : M.obj) :=
  ∃ p v, j.up p = P ∧ Derives N a b p v ∧
    ∀ s, N.mem s b → (M.mem (j.up s) V ↔ N.mem s v)

omit zm in
theorem correspondsDef (tr : Transparent j) (a b : N.obj) :
    DefRel M (Corresponds j a b) := by
  have dr := tr (Derives N a b) (by apply D.binary;apply D.derives <;> fo)
  let R := fun P V => ∃ v, RelUp j (Derives N a b) P v ∧
    ∀ s, M.mem s (j.up b) → (M.mem s V ↔ M.mem s v)
  have d : DefRel M R := by apply D.binary;unfold R;repeat' first | apply two dr | foStep
  have eq : R = Corresponds j a b := by
    funext P V
    apply propext
    constructor
    · rintro ⟨_,⟨p,v,rfl,rfl,k⟩,h⟩
      exact ⟨_,_,rfl,k,fun s hs => (h _ (j.mem.mpr hs)).trans j.mem⟩
    rintro ⟨_,_,rfl,k,h⟩
    refine ⟨_,RelUp.spec.mpr k,fun s hs => ?_⟩
    obtain ⟨_,l,rfl⟩ := (j.members _ _).mp hs
    exact (h _ l).trans j.mem.symm
  exact eq ▸ d

theorem Atom.inner (hb : Stacks N a b) (hB : Stacks M (j.up a) B) (h : Atom M B P V) :
    Corresponds j a b P V := by
  rcases h with ⟨rfl,rfl⟩|⟨i,k,hi,hk,⟨l,e⟩|⟨l,e⟩⟩
  · exact ⟨_,_,j.empty,derivesAtom (.inl ⟨rfl,rfl⟩),fun s _ =>
      iff_of_false (zm.empty_spec _) (zn.empty_spec _)⟩
  · obtain ⟨i,u,rfl⟩ := natDown hi j
    obtain ⟨k,w,rfl⟩ := natDown hk j
    obtain ⟨_,rfl,rfl⟩ := l
    obtain ⟨v,hv⟩ := separate b (P:=fun s => ∃ x, N.atPair s i x ∧ N.atPair s k x) (by fo)
    refine ⟨_,_,?_,derivesAtom (.inr ⟨_,_,u,w,.inl ⟨isNode ..,hv⟩⟩),fun s hs => ?_⟩
    · simp [node]
    rw [e,hv,and_iff_right (stackUp hb hB hs),and_iff_right hs]
    constructor
    · rintro ⟨x,g,q⟩
      have m := graph ((hb _).mp hs)
      rw [(val (j.graphUp m) g).2,j.evaluate m u] at q
      exact ⟨_,m.2 _ u,j.edge.mp q⟩
    exact fun ⟨_,g,q⟩ => ⟨_,j.edge.mpr g,j.edge.mpr q⟩
  obtain ⟨i,u,rfl⟩ := natDown hi j
  obtain ⟨k,w,rfl⟩ := natDown hk j
  obtain ⟨_,rfl,rfl⟩ := l
  obtain ⟨v,hv⟩ := separate b
    (P:=fun s => ∃ x y, N.atPair s i x ∧ N.atPair s k y ∧ N.mem x y) (by fo)
  refine ⟨_,_,?_,derivesAtom (.inr ⟨_,_,u,w,.inr ⟨isNode ..,hv⟩⟩),fun s hs => ?_⟩
  · simp [node,oneUp j]
  rw [e,hv,and_iff_right (stackUp hb hB hs),and_iff_right hs]
  constructor
  · rintro ⟨x,y,g,q,r⟩
    have m := graph ((hb _).mp hs)
    rw [(val (j.graphUp m) g).2,j.evaluate m u,(val (j.graphUp m) q).2,j.evaluate m w] at r
    exact ⟨_,_,m.2 _ u,m.2 _ w,j.mem.mp r⟩
  exact fun ⟨_,_,g,q,r⟩ => ⟨_,_,j.edge.mpr g,j.edge.mpr q,j.mem.mpr r⟩

theorem derivesInner (tr : Transparent j) (hb : Stacks N a b) (hB : Stacks M (j.up a) B)
    (h : Derives M (j.up a) B P V) : Corresponds j a b P V := by
  apply h.induction (correspondsDef tr a b)
  intro t p v e ih
  rcases e with h|⟨_,_,_,_,l,m,⟨_,rfl,rfl⟩,k⟩|⟨_,_,l,⟨_,rfl,rfl⟩,k⟩
  · exact h.inner hb hB
  · obtain ⟨_,x,rfl,hx,g⟩ := ih _ _ l
    obtain ⟨_,y,rfl,hy,q⟩ := ih _ _ m
    obtain ⟨_,w⟩ := separate b (P:=fun s => N.mem s x → N.mem s y) (by fo)
    refine ⟨_,_,?_,derivesImpl hx hy ⟨isNode ..,w⟩,fun s hs => ?_⟩
    · simp [node,twoUp j]
    rw [k,w,and_iff_right (stackUp hb hB hs),and_iff_right hs,g s hs,q s hs]
  obtain ⟨_,x,rfl,hx,g⟩ := ih _ _ l
  obtain ⟨_,w⟩ := separate b (P:=fun s =>
    ∀ y, N.mem y a → ∀ t, N.mem t b → Pushes N y s t → N.mem t x)
    (by repeat' stackStep)
  refine ⟨_,_,?_,derivesAll hx ⟨isNode ..,w⟩,fun s hs => ?_⟩
  · simp [node,j.succ,twoUp j]
  rw [k,w,and_iff_right (stackUp hb hB hs),and_iff_right hs]
  constructor
  · intro r y hy u hu pu
    exact (g _ hu).mp (r _ (j.mem.mpr hy) _ (stackUp hb hB hu) (pushesUp pu ((hb _).mp hs)))
  intro r y hy u hu pu
  obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hy
  obtain ⟨_,ht,pt,rfl⟩ := pushDown hb hB hs hu pu
  exact (g _ ht).mpr (r _ hi _ ht pt)

theorem truthAgreement (tr : Transparent j) (hb : Stacks N a b) (hB : Stacks M (j.up a) B)
    (h : Derives N a b p v) : ∃ V, Derives M (j.up a) B (j.up p) V ∧
      ∀ s, N.mem s b → (M.mem (j.up s) V ↔ N.mem s v) := by
  obtain ⟨V,k⟩ := derivesOuter tr h B
  obtain ⟨_,_,e,l,g⟩ := derivesInner tr hb hB k
  obtain rfl := j.injective e
  obtain rfl := l.unique h
  exact ⟨_,k,g⟩

end IU611.L
