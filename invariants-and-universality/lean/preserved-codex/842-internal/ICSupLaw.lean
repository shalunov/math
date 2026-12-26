import ICLawSum
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

def supValues (B a r : V) := ∀ t, e t r ↔ ∃ m s, e m B ∧ G m a s ∧ e t s
def lawSup (z w X B m : V) := law z w (allY X) m ∧ ∀ a r, G m a r → supValues B a r
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem supAt (lb : ∀ m, e m B → law z w (allY X) m)
    (bd : Mass h) (ub : ∀ m, e m B → mass h m X ≤ bd) (a : V) :
    ∃ s : Mass h, sub a X → supValues B a s.val := by
  have : Nonempty V := ⟨z⟩
  by_cases ax : sub a X
  · obtain ⟨D,d⟩ := h.repl B (fun m t => G m a t) (by fm) (fun m mb => (lb m mb).1.2 _ ax)
    obtain ⟨s,ps⟩ := h.supMass D bd (by
      intro t td
      obtain ⟨m,mb,mt⟩ := (d _).mp td
      have lm := lb _ mb
      rw [← h.valMass lm mt]
      exact ⟨(mass h m a).ok,(h.massMono lm ax (.refl _)).trans (ub m mb)⟩)
    refine ⟨s,fun _ t => (ps t).trans ?_⟩
    constructor
    · rintro ⟨r,rd,tr⟩
      obtain ⟨m,mb,mr⟩ := (d _).mp rd
      exact ⟨m,r,mb,mr,tr⟩
    · rintro ⟨m,r,mb,mr,tr⟩
      exact ⟨r,(d _).mpr ⟨m,mb,mr⟩,tr⟩
  · exact ⟨0,fun t => (ax t).elim⟩

theorem supLe (lb : ∀ m, e m B → law z w (allY X) m) (s t : Mass h)
    (p : supValues B a s.val) (bd : ∀ m, e m B → mass h m a ≤ t) : s ≤ t := by
  intro i u
  obtain ⟨m,r,mb,ar,ir⟩ := (p i).mp u
  rw [← h.valMass (lb _ mb) ar] at ir
  exact bd m mb i ir

theorem leSup (lm : law z w (allY X) m) (mb : e m B) (ax : sub a X)
    (s : Mass h) (p : supValues B a s.val) : mass h m a ≤ s :=
  fun t ht => (p t).mpr ⟨m,_,mb,h.atMass lm ax,ht⟩

theorem lawSupUnique (p : lawSup z w X B m) (q : lawSup z w X B n) : m = n := by
  apply h.lawEq p.1 q.1
  intro a ax
  exact Mass.ext (h.ext fun t => (p.2 _ _ (h.atMass p.1 ax) t).trans
    (q.2 _ _ (h.atMass q.1 ax) t).symm)

theorem supLaws (lb : ∀ m, e m B → law z w (allY X) m)
    (bd : Mass h) (ub : ∀ m, e m B → mass h m X ≤ bd)
    (ne : ∃ m, e m B)
    (dir : ∀ m n, e m B → e n B → ∃ p, e p B ∧ leM m p ∧ leM n p) :
    ∃ m, lawSup z w X B m := by
  have : Nonempty V := ⟨z⟩
  let v := fun a => (h.supAt lb bd ub a).choose
  have sv (a : V) (ax : sub a X) : supValues B a (v a).val := (h.supAt lb bd ub a).choose_spec ax
  have lo {a m : V} (mb : e m B) (ax : sub a X) := h.leSup (lb m mb) mb ax (v a) (sv _ ax)
  have pay (a : V) (ax : sub a X) (p : Q h) (t : permits (v a).val p) :
      ∃ m, e m B ∧ permits (mass h m a).val p := by
    rcases t with np|⟨x,xv,o⟩
    · obtain ⟨m,mb⟩ := ne
      exact ⟨m,mb,.inl np⟩
    · obtain ⟨m,r,mb,ar,xr⟩ := (sv _ ax x).mp xv
      rw [← h.valMass (lb _ mb) ar] at xr
      exact ⟨m,mb,.inr ⟨x,xr,o⟩⟩
  obtain ⟨m,lm,pm⟩ := h.existsLaw X (supValues B) (by fm) v (by
    intro a ax r
    exact ⟨fun p => h.ext fun t => (p t).trans (sv a ax t).symm,by rintro rfl; exact sv _ ax⟩)
    (by
      have zx : sub z X := fun i iz => (h.empty _ iz).elim
      exact le_antisymm (h.supLe lb _ _ (sv _ zx) fun _ mb =>
        (h.massZero (lb _ mb)).le) (Mass.nn _)) (by
      intro a b c ax bx cx dj un
      apply le_antisymm
      · apply h.compareCuts (v a + v b).ok (v c).ok
        intro p t
        obtain ⟨u,j,ua,jb,lt⟩ := h.budgetSplit (v a).ok (v b).ok (Mass.sum _ _) p t
        obtain ⟨m,mb,mu⟩ := pay a ax u ua
        obtain ⟨n,nb,nj⟩ := pay b bx j jb
        obtain ⟨l,lb',ml,nl⟩ := dir _ _ mb nb
        have ll := lb _ lb'
        have mu' := (h.massLe (lb _ mb) ll).mp ml a ax
        have nj' := (h.massLe (lb _ nb) ll).mp nl b bx
        have lt' := h.budgetBound (mass h l a).ok (mass h l b).ok (Mass.sum _ _)
          (show permits _ u from mu.imp_right (G.liftSub mu'))
          (show permits _ j from nj.imp_right (G.liftSub nj')) lt
        rw [h.massSplit ll ax bx cx dj un] at lt'
        exact G.liftSub (lo lb' cx) lt'
      · apply h.supLe lb _ _ (sv _ cx)
        intro m mb
        rw [← h.massSplit (lb _ mb) ax bx cx dj un]
        exact add_le_add (lo mb ax) (lo mb bx)) (by
      intro f a ff ua gr ax r bound
      apply h.supLe lb _ _ (sv _ ax)
      intro m mb
      exact h.limitLe (lb _ mb) ff ua gr ax fun i b ib =>
        (lo mb (ff.typed ib).2).trans (bound i b ib))
  refine ⟨m,lm,?_⟩
  intro a r ar
  have ax := (lm.1.typed ar).1
  rw [← h.valMass lm ar,pm a ax]
  exact sv _ ax
end ZF
end
end IU842
