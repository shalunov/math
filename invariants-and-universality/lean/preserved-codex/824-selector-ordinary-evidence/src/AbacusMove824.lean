import AbacusTableau824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
open IU16410
namespace Brief824.Abacus
universe u
variable {M : Sets.{u}} (h : ZF M)

/-- Reading a unary stack only needs the first blank, not its cardinality. -/
def blank (M : Sets.{u}) (D k m : M.obj) :=
  nat M m ∧ ¬ M.atPair D k m ∧ ∀ b, M.mem b m → M.atPair D k b
def add (M : Sets.{u}) (D T k : M.obj) :=
  ∃ m, blank M D k m ∧ ∀ b, nat M b → (M.atPair T k b ↔ b = m ∨ M.atPair D k b)
def same (M : Sets.{u}) (D T k : M.obj) :=
  ∀ b, nat M b → (M.atPair T k b ↔ M.atPair D k b)

def move (M : Sets.{u}) (y program i D j T : M.obj) :=
  ∃ u a b c, instruction M (M.app program i) u a b c ∧
    (∀ k, nat M k → k ≠ a → same M D T k) ∧
    ((u = M.empty ∧ add M D T a ∧ j = b) ∨
     (u = M.one ∧ ((¬ M.atPair D a M.empty ∧ same M D T a ∧ j = b) ∨
        (add M T D a ∧ j = c))) ∨
     (¬ M.mem u M.two ∧ same M D T a ∧ ∃ m, blank M D a m ∧
       ((M.atPair y m M.one ∧ j = b) ∨ (M.atPair y m M.empty ∧ j = c))))

include h
theorem blank_iff {D k v : M.obj} (s : height M D k v) (m : M.obj) :
    blank M D k m ↔ m = v := by
  constructor
  · rintro ⟨nm,em,full⟩
    rcases h.omega_ord.2.2 _ _ nm s.1 with e|e|e
    · exact e
    · exact False.elim (em ((s.2 _ nm).mpr e))
    · exact False.elim (h.no_loop _ ((s.2 _ s.1).mp (full _ e)))
  · rintro rfl
    exact ⟨s.1,fun e => h.no_loop _ ((s.2 _ s.1).mp e),
      fun _ e => (s.2 _ (h.lt_nat s.1 e)).mpr e⟩

theorem same_iff {D T k v w : M.obj} (s : height M D k v) (t : height M T k w) :
    same M D T k ↔ w = v := by
  constructor
  · intro e
    exact same_height h t ⟨s.1,fun b nb => (e _ nb).trans (s.2 b nb)⟩
  · rintro rfl
    exact fun b nb => (t.2 b nb).trans (s.2 b nb).symm

theorem add_iff {D T k v w : M.obj} (s : height M D k v) (t : height M T k w) :
    add M D T k ↔ w = M.succ v := by
  constructor
  · rintro ⟨m,bm,update⟩
    have e := (blank_iff h s m).mp bm
    subst m
    refine same_height h t ⟨h.succ_nat s.1,?_⟩
    intro b nb
    rw [update b nb,s.2 _ nb,h.succ_iff]
  · rintro rfl
    refine ⟨_,(blank_iff h s _).mpr rfl,?_⟩
    intro b nb
    rw [s.2 _ nb,t.2 _ nb,h.succ_iff]

theorem empty_iff {D k v : M.obj} (s : height M D k v) :
    ¬ M.atPair D k M.empty ↔ v = M.empty := by
  rw [s.2 _ h.zero_nat]
  constructor
  · intro n
    exact (((h.succ_iff ..).mp (h.zero_le s.1)).resolve_right n).symm
  · rintro rfl
    exact h.empty_spec _

theorem step_iff {y l program op reg yes no i D T j f g : M.obj}
    (hy : real M y) (tab : Oracle.tables M l op reg yes no)
    (c : compiles M l program op reg yes no) (il : M.mem i l)
    (d : mirrors M D f) (t : mirrors M T g) :
    move M y program i D j T ↔ step M y op reg yes no i f j g := by
  have inst := c i il
  have a := (tab.2.2.1.2 i il).1
  have v := d _ a
  have w := t _ a
  have stay : (∀ k, nat M k → k ≠ M.app reg i → same M D T k) ↔
      (∀ k, nat M k → k ≠ M.app reg i → M.app g k = M.app f k) :=
    forall_congr' fun k => imp_congr_right fun nk => imp_congr_right fun _ =>
      same_iff h (d k nk) (t k nk)
  have test : (∃ m, blank M D (M.app reg i) m ∧
        ((M.atPair y m M.one ∧ j = M.app yes i) ∨ (M.atPair y m M.empty ∧ j = M.app no i))) ↔
      ((M.app y (M.app f (M.app reg i)) = M.one ∧ j = M.app yes i) ∨
        (M.app y (M.app f (M.app reg i)) = M.empty ∧ j = M.app no i)) := by
    simp only [blank_iff h v,exists_eq_left,h.cell_app hy v.1]
  constructor
  · rintro ⟨u,A,b,C,ins,e,q⟩
    obtain ⟨rfl',rfl'',rfl''',rfl''''⟩ := deterministic h ins inst
    subst u A b C
    rw [add_iff h v w,empty_iff h v,same_iff h v w,add_iff h w v,test] at q
    refine ⟨stay.mp e,?_⟩
    rcases q with ⟨x,y',z⟩ | ⟨x,q⟩ | p
    · exact .inl ⟨x,z,y'⟩
    · rcases q with ⟨e₁,e₂,e₃⟩ | p
      · exact .inr (.inl ⟨x,.inl ⟨e₁,e₃,e₂⟩⟩)
      · exact .inr (.inl ⟨x,.inr p⟩)
    · exact .inr (.inr p)
  · rintro ⟨e,q⟩
    refine ⟨_,_,_,_,inst,stay.mpr e,?_⟩
    rw [add_iff h v w,empty_iff h v,same_iff h v w,add_iff h w v,test]
    rcases q with ⟨x,y',z⟩ | ⟨x,q⟩ | p
    · exact .inl ⟨x,z,y'⟩
    · rcases q with ⟨e₁,e₂,e₃⟩ | p
      · exact .inr (.inl ⟨x,.inl ⟨e₁,e₃,e₂⟩⟩)
      · exact .inr (.inl ⟨x,.inr p⟩)
    · exact .inr (.inr p)
end Brief824.Abacus
