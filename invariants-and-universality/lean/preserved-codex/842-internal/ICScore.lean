import ICBounds

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A C X Y L : V}
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem diffExists (a b : V) : ∃ c, difference a b c := by
  have : Nonempty V := ⟨z⟩
  exact h.sep a (fun t => ¬e t b) (by fm)

def remove (a b : V) := (h.diffExists a b).choose
theorem remDef (a b : V) : difference a b (h.remove a b) :=
  (h.diffExists a b).choose_spec
theorem remSub (a b : V) : sub (h.remove a b) a :=
  fun _ t => ((h.remDef _ _ _).mp t).1
theorem remEq (d : difference a b c) : h.remove a b = c :=
  h.ext fun i => (h.remDef a b i).trans (d i).symm
theorem remAnti (X : V) (ab : sub a b) : sub (h.remove X b) (h.remove X a) :=
  fun i t => (h.remDef _ _ _).mpr (((h.remDef _ _ _).mp t).imp_right (mt (ab i)))
theorem remInvol (ax : sub a X) : h.remove X (h.remove X a) = a := by
  apply h.remEq
  intro i
  have hi := ax i
  rw [h.remDef]; tauto

theorem massComplement (lm : law z w (allY X) m) (ax : sub a X) :
    mass h m a + mass h m (h.remove X a) = mass h m X := by
  apply h.massSplit lm ax (h.remSub _ _) (.refl _)
  · exact fun i ia id => ((h.remDef _ _ _).mp id).2 ia
  · intro i; have p := ax i; rw [h.remDef]; tauto

theorem massMod (lm : law z w (allY X) m) (ax : sub a X) (bx : sub b X)
    (un : ∀ t, e t c ↔ e t a ∨ e t b) (ab : ∀ t, e t d ↔ e t a ∧ e t b) :
    mass h m c + mass h m d = mass h m a + mass h m b := by
  have cx : sub c X := fun _ t => ((un _).mp t).elim (ax _) (bx _)
  have dx : sub d X := fun _ t => ax _ ((ab _).mp t).1
  have ux := (h.remSub b a).trans bx
  have ca := h.massSplit lm ax ux cx
    (fun i ia ib => ((h.remDef _ _ _).mp ib).2 ia)
    (fun i => by rw [un,h.remDef]; tauto)
  have bd := h.massSplit lm ux dx bx
    (fun i iu id => ((h.remDef _ _ _).mp iu).2 ((ab _).mp id).1)
    (fun i => by rw [ab,h.remDef]; tauto)
  rw [← ca,← bd,add_assoc]

def score (X m n a : V) := mass h m a + mass h n (h.remove X a)

theorem scoreMod (lm : law z w (allY X) m) (ln : law z w (allY X) n)
    (ax : sub a X) (bx : sub b X)
    (un : ∀ t, e t c ↔ e t a ∨ e t b) (ab : ∀ t, e t d ↔ e t a ∧ e t b) :
    h.score X m n c + h.score X m n d = h.score X m n a + h.score X m n b := by
  have u (i : V) : e i (h.remove X d) ↔ e i (h.remove X a) ∨ e i (h.remove X b) := by
    rw [h.remDef,ab,h.remDef,h.remDef]; tauto
  have v (i : V) : e i (h.remove X c) ↔ e i (h.remove X a) ∧ e i (h.remove X b) := by
    rw [h.remDef,un,h.remDef,h.remDef]; tauto
  have eq := h.massMod ln (h.remSub X a) (h.remSub X b) u v
  unfold score
  rw [add_add_add_comm,h.massMod lm ax bx un ab,
    add_comm (mass h n (h.remove X c)),eq]
  ac_rfl

theorem scoreDiff (ln : law z w (allY X) n) (ax : sub a X)
    (p q : Mass h) :
    p ≤ h.score X m n a + q ↔
      (p + mass h n a) ≤ (q + mass h n X) + mass h m a := by
  rw [← add_le_add_iff_right (mass h n a),← h.massComplement ln ax]
  unfold score
  exact iff_of_eq (congrArg (fun r => p + mass h n a ≤ r) (by ac_rfl))

theorem scoreUnion (lm : law z w (allY X) m) (ln : law z w (allY X) n)
    (ff : fn f (N w) (allY X)) (ua : unionSeq w f a)
    (gr : growing f) (ax : sub a X) {p q : Mass h}
    (lo : ∀ i b, G f i b → p ≤ h.score X m n b + q) : p ≤ h.score X m n a + q := by
  rw [h.scoreDiff ln ax]
  apply h.belowLimit ln ff ua gr ax
  intro i b ib
  have bx := (ff.typed ib).2
  have ba : sub b a := fun t tb => (ua _).mpr ⟨i,b,(ff.typed ib).1,ib,tb⟩
  exact ((h.scoreDiff ln bx _ _).mp (lo i b ib)).trans
    (add_le_add le_rfl (h.massMono lm ba ax))

theorem scoreCap (lm : law z w (allY X) m) (ln : law z w (allY X) n)
    (ff : fn f (N w) (allY X)) (ca : capSeq w f a)
    (sh : shrinking f) (ax : sub a X) {p q : Mass h}
    (lo : ∀ i b, G f i b → p ≤ h.score X m n b + q) : p ≤ h.score X m n a + q := by
  obtain ⟨g,fg,cg⟩ := h.complements (h.fullField X) ff
  have gr : growing g := by
    intro i j b c ij ib jc
    obtain ⟨u,iu⟩ := ff.val (fg.typed ib).1
    obtain ⟨v,jv⟩ := ff.val (fg.typed jc).1
    rw [← h.remEq (cg _ _ _ (fg.typed ib).1 iu ib),
      ← h.remEq (cg _ _ _ (fg.typed jc).1 jv jc)]
    exact h.remAnti X (sh _ _ _ _ ij iu jv)
  have ua : unionSeq w g (h.remove X a) := by
    intro t
    rw [h.remDef,ca]
    constructor
    · rintro ⟨tx,no⟩
      simp only [not_forall] at no
      obtain ⟨i,b,ni,ib,tb⟩ := no
      obtain ⟨c,ic⟩ := fg.val ni
      exact ⟨i,c,ni,ic,(cg i b c ni ib ic t).mpr ⟨tx,tb⟩⟩
    · rintro ⟨i,c,ni,ic,tc⟩
      obtain ⟨b,ib⟩ := ff.val ni
      obtain ⟨tx,no⟩ := (cg _ _ _ ni ib ic t).mp tc
      exact ⟨tx,fun l => no (l i b ni ib)⟩
  have flip {b : V} (bx : sub b X) : h.score X m n b = h.score X n m (h.remove X b) := by
    unfold score; rw [h.remInvol bx,add_comm]
  rw [flip ax]
  apply h.scoreUnion ln lm fg ua gr (h.remSub _ _)
  intro i c ic
  have ni := (fg.typed ic).1
  obtain ⟨b,ib⟩ := ff.val ni
  rw [← h.remEq (cg _ _ _ ni ib ic),← flip (ff.typed ib).2]
  exact lo i b ib
end ZF
end
end IU842
