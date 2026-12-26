import ICDivide
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem lawEq (lm : law z w (allY X) m) (ln : law z w (allY X) n)
    (eq : ∀ a, sub a X → mass h m a = mass h n a) : m = n := by
  apply h.fnExt lm.1 ln.1
  intro a r ar
  have ax := (lm.1.typed ar).1
  rw [← h.valMass lm ar,eq a ax]
  exact h.atMass ln ax

theorem limitLe (lm : law z w (allY X) m) (ff : fn f (N w) (allY X))
    (ua : unionSeq w f a) (gr : growing f) (ax : sub a X) {r : Mass h}
    (bd : ∀ i b, G f i b → mass h m b ≤ r) : mass h m a ≤ r := by
  intro t ht
  obtain ⟨i,b,u,ib,bu,tu⟩ := (lm.2.2.2 _ _ _ ff ua (h.atMass lm ax) gr t).mp ht
  rw [← h.valMass lm bu] at tu
  exact bd _ _ ib _ tu

theorem existsLaw (X : V) (P : V → V → Prop) (dP : D₂ P)
    (v : V → Mass h) (val : ∀ a, sub a X → ∀ r, P a r ↔ r = (v a).val)
    (zero : v z = 0) (sum : ∀ a b c, sub a X → sub b X → sub c X →
      (∀ i, e i a → ¬ e i b) → (∀ i, e i c ↔ e i a ∨ e i b) → v a + v b = v c)
    (lim : ∀ f a, fn f (N w) (allY X) → unionSeq w f a → growing f → sub a X →
      ∀ r : Mass h, (∀ i b, G f i b → v b ≤ r) → v a ≤ r) :
    ∃ m, law z w (allY X) m ∧ ∀ a, sub a X → mass h m a = v a := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨m,mf,pm⟩ := h.assignOn (X := allY X) (h.pow X) P dP (cut z w)
    (fun a ax => ⟨_,(val a ax _).mpr rfl,fun _ t => (val a ax _).mp t⟩)
    (fun a r ax t => by rw [(val a ax _).mp t]; exact (v a).ok)
  have g {a r : V} (ar : G m a r) : r = (v a).val :=
    (val a (mf.typed ar).1 r).mp ((pm _ _).mp ar).2
  have av {a : V} (ax : sub a X) : G m a (v a).val :=
    (pm _ _).mpr ⟨ax,(val a ax _).mpr rfl⟩
  suffices lm : law z w (allY X) m from
    ⟨m,lm,fun _ ax => Mass.ext (h.valMass lm (av ax))⟩
  have zz : sub z X := fun _ t => (h.empty _ t).elim
  refine ⟨mf,by simpa only [zero,Mass.zeroVal] using av zz,?_,?_⟩
  · intro a b c r s t ar bs ct dj un
    rw [g ar,g bs,g ct,← sum _ _ _ (mf.typed ar).1 (mf.typed bs).1 (mf.typed ct).1 dj un]
    exact Mass.sum _ _
  · intro f a r ff ua ar gr t
    have ax := (mf.typed ar).1
    have le {i b : V} (ib : G f i b) : v b ≤ v a := by
      have ba : sub b a := fun _ xb => (ua _).mpr ⟨i,b,(ff.typed ib).1,ib,xb⟩
      have u (i : V) : e i a ↔ e i b ∨ e i (h.remove a b) := by
        have o := ba i
        rw [h.remDef]; tauto
      exact (le_add_of_nonneg_right (Mass.nn _)).trans (sum b _ _ (ff.typed ib).2
        ((h.remSub _ _).trans ax) ax (fun i ib ic => ((h.remDef _ _ _).mp ic).2 ib) u).le
    rw [g ar]
    constructor
    · intro ht
      obtain ⟨L,pL⟩ := h.repl w (fun i r => ∃ b, G f i b ∧ G m b r) (by fm) (by
        intro i ni
        obtain ⟨b,ib⟩ := ff.val ni
        refine ⟨_,⟨b,ib,av (ff.typed ib).2⟩,?_⟩
        rintro s ⟨c,ic,cs⟩
        rw [ff.unique ic ib ni] at cs
        exact g cs)
      obtain ⟨s,ps⟩ := h.supMass L (v a) (by
        intro u ul
        obtain ⟨i,_,b,ib,bu⟩ := (pL _).mp ul
        rw [g bu]
        exact ⟨(v b).ok,le ib⟩)
      have ub := lim f a ff ua gr ax s (by
        intro i b ib k kt
        exact (ps k).mpr ⟨_,(pL _).mpr ⟨i,(ff.typed ib).1,b,ib,av (ff.typed ib).2⟩,kt⟩)
      obtain ⟨u,ul,tu⟩ := (ps t).mp (ub t ht)
      obtain ⟨i,_,b,ib,bu⟩ := (pL _).mp ul
      exact ⟨i,b,u,ib,bu,tu⟩
    · rintro ⟨i,b,s,ib,bs,ts⟩
      rw [g bs] at ts
      exact le ib _ ts
end ZF
end
end IU842
