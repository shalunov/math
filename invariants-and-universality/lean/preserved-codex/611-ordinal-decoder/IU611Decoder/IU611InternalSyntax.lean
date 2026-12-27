import IU611DefinableInclusion

/-! Syntax from an inner satisfaction table has an outer evaluation.
Induction uses the outer rank of the code and permits ill-founded models. -/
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

theorem Node.up (j : Inclusion N M) (h : Node N p a x y) :
    Node M (j.up p) (j.up a) (j.up x) (j.up y) := by
  obtain ⟨_,rfl,rfl⟩ := h
  rw [j.ordered,j.ordered]
  exact isNode ..

theorem Node.children (h : Node M P A X Y) (k : VStage M I T) (m : M.mem P T) :
    ∃ i t, M.mem i I ∧ VStage M i t ∧ M.mem X t ∧ M.mem Y t := by
  obtain ⟨v,rfl,rfl⟩ := h
  obtain ⟨i,t,l,o,r⟩ := (k.mem _).mp m
  have e : M.mem (M.pair A (M.ordered X Y)) t := r _ ((zm.pair_spec ..).mpr (.inr rfl))
  have g := o.trans _ e _ ((zm.pair_spec ..).mpr (.inr rfl))
  have w := o.trans _ g _ ((zm.pair_spec ..).mpr (.inr rfl))
  exact ⟨_,_,l,o,o.trans _ w _ ((zm.pair_spec ..).mpr (.inl rfl)),
    o.trans _ w _ ((zm.pair_spec ..).mpr (.inr rfl))⟩

theorem natUp (j : Inclusion N M) (h : N.mem i N.omega) : M.mem (j.up i) M.omega :=
  j.omega ▸ j.mem.mpr h

theorem Atom.outer (j : Inclusion N M) (h : Atom N b p v) (A B : M.obj) :
    ∃ V, Derives M A B (j.up p) V := by
  rcases h with ⟨rfl,_⟩|⟨i,k,hi,hk,⟨l,_⟩|⟨l,_⟩⟩
  · exact ⟨_,derivesAtom (.inl ⟨j.empty,rfl⟩)⟩
  · obtain ⟨_,e⟩ := separate B (P:=fun s =>
      ∃ x, M.atPair s (j.up i) x ∧ M.atPair s (j.up k) x) (by fo)
    exact ⟨_,derivesAtom (.inr ⟨_,_,natUp j hi,natUp j hk,.inl ⟨j.empty ▸ l.up j,e⟩⟩)⟩
  obtain ⟨_,e⟩ := separate B (P:=fun s =>
    ∃ x y, M.atPair s (j.up i) x ∧ M.atPair s (j.up k) y ∧ M.mem x y) (by fo)
  exact ⟨_,derivesAtom (.inr ⟨_,_,natUp j hi,natUp j hk,.inr ⟨oneUp j ▸ l.up j,e⟩⟩)⟩

theorem derivesOuter (tr : Transparent j) (h : Derives N a b p v) (B : M.obj) :
    ∃ V, Derives M (j.up a) B (j.up p) V := by
  have dr := tr (Derives N a b) (by apply D.binary;apply D.derives <;> fo)
  let F := fun i => ∃ t x y, VStage M i t ∧ M.mem x t ∧ RelUp j (Derives N a b) x y ∧
    ¬ ∃ u, Derives M (j.up a) B x u
  have d : D (Context.base M) F := by
    unfold F
    repeat' first | apply D.vStage | apply two dr | apply D.derives | foStep
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,_,o,l⟩ := vCovers (j.up p)
  obtain ⟨i,_,⟨t,_,_,k,lt,⟨p,v,rfl,rfl,hp⟩,no⟩,low⟩ :=
    leastOrd d ⟨_,o.1,_,_,_,o,l,RelUp.spec.mpr h,bad⟩
  have prev {m t q w} (mi : M.mem m i) (st : VStage M m t) (mq : M.mem (j.up q) t)
      (qv : Derives N a b q w) : ∃ u, Derives M (j.up a) B (j.up q) u :=
    Classical.byContradiction fun n => low _ mi ⟨_,_,_,st,mq,RelUp.spec.mpr qv,n⟩
  apply no
  obtain ⟨_,e,u⟩ := hp.invert
  rcases e with atom|⟨_,_,_,_,l,m,q,_⟩|⟨_,_,l,q,_⟩
  · exact atom.outer j _ _
  · have nq := q.up j
    obtain ⟨_,_,mi,st,g₁,g₂⟩ := nq.children k lt
    obtain ⟨x,dx⟩ := prev mi st g₁ (u _ _ l)
    obtain ⟨y,dy⟩ := prev mi st g₂ (u _ _ m)
    obtain ⟨_,g⟩ := separate B (P:=fun s => M.mem s x → M.mem s y) (by fo)
    exact ⟨_,derivesImpl dx dy ⟨twoUp j ▸ nq,g⟩⟩
  have nq := q.up j
  obtain ⟨_,_,mi,st,g₁,_⟩ := nq.children k lt
  obtain ⟨x,dx⟩ := prev mi st g₁ (u _ _ l)
  obtain ⟨_,g⟩ := separate B (P:=fun s => ∀ y, M.mem y (j.up a) →
    ∀ t, M.mem t B → Pushes M y s t → M.mem t x) (by repeat' stackStep)
  rw [j.succ,twoUp j] at nq
  exact ⟨_,derivesAll dx ⟨nq,g⟩⟩

end IU611.L
