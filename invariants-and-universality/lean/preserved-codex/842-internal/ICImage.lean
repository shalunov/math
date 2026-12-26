import ICScore

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A C X Y L K M : V}
def image (q K a : V) := ∀ y, e y a ↔ ∃ x, e x K ∧ G q x y
def scoreCode (z w Y m n a t : V) :=
  ∃ b u v, difference Y a b ∧ G m a u ∧ G n b v ∧ plus z w u v t
def imageScore (z w Y m n q K t : V) := ∃ a, image q K a ∧ scoreCode z w Y m n a t

noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem imageExists (fq : fn q (members C) (members Y)) (K : V) :
    ∃! a, image q K a := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨a,ha⟩ := h.sep Y (fun y => ∃ x, e x K ∧ G q x y) (by fm)
  have im : image q K a := fun y => (ha _).trans
    (and_iff_right_of_imp fun ⟨_,_,xy⟩ => (fq.typed xy).2)
  exact ⟨a,im,fun _ m => h.ext fun y => (m _).trans (im _).symm⟩

omit h in
theorem imageSub (fq : fn q (members C) (members Y)) (im : image q K a) : sub a Y := by
  intro y ya
  obtain ⟨_,_,xy⟩ := (im y).mp ya
  exact (fq.typed xy).2

theorem scoreIff (lm : law z w (allY Y) m) (ln : law z w (allY Y) n) (ay : sub a Y) :
    scoreCode z w Y m n a t ↔ t = (h.score Y m n a).val := by
  constructor
  · rintro ⟨b,r,s,d,ar,bs,add⟩
    have eq := h.remEq d
    subst b
    rw [← h.valMass lm ar,← h.valMass ln bs] at add
    exact h.plusUnique add (Mass.sum _ _)
  · rintro rfl
    exact ⟨_,_,_,h.remDef Y a,h.atMass lm ay,h.atMass ln (h.remSub Y a),Mass.sum _ _⟩

theorem imageScoreIff (fq : fn q (members C) (members Y))
    (lm : law z w (allY Y) m) (ln : law z w (allY Y) n) (im : image q K a) :
    imageScore z w Y m n q K t ↔ t = (h.score Y m n a).val := by
  constructor
  · rintro ⟨b,ib,sb⟩
    rw [(h.imageExists fq K).unique ib im] at sb
    exact (h.scoreIff lm ln (imageSub fq im)).mp sb
  · exact fun e => ⟨a,im,(h.scoreIff lm ln (imageSub fq im)).mpr e⟩

theorem scoreBound (lm : law z w (allY Y) m) (ln : law z w (allY Y) n) (ay : sub a Y) :
    h.score Y m n a ≤ mass h m Y + mass h n Y :=
  add_le_add (h.massMono lm ay (.refl _)) (h.massMono ln (h.remSub _ _) (.refl _))

omit h in
theorem inverseSub (fq : fn q (members C) (members Y)) (im : image q K a)
    (kc : sub K C) (iv : inverseImage q a b) : sub K b := by
  intro t tk
  obtain ⟨y,ty'⟩ := fq.val (kc _ tk)
  exact (iv _).mpr ⟨y,ty',(im _).mpr ⟨t,tk,ty'⟩⟩

theorem imageApprox (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (lm : law z w (allY Y) m)
    (lift' : lifted z w C Y q m M) (ay : sub a Y)
    (u : Q h) (um : permits (mass h m a).val u) :
    ∃ K b, compact w C K ∧ image q K b ∧ sub b a ∧ permits (mass h m b).val u := by
  obtain ⟨I,ia⟩ := h.inverseExists fq a
  have mi := lift'.2 _ _ _ ia (h.atMass lm ay)
  have ex : ∃ K, compact w C K ∧ sub K I ∧ permits (mass h M K).val u := by
    rcases um with eq|⟨p,pm,o⟩
    · exact ⟨z,h.emptyCompact C,fun _ t => (h.empty _ t).elim,.inl eq⟩
    obtain ⟨K,s,ck,ki,ks,ps⟩ := h.allRegular ad cantor lift'.1 mi _ pm
    exact ⟨K,ck,ki,.inr ⟨p,h.valMass lift'.1 ks |>.symm ▸ ps,o⟩⟩
  obtain ⟨K,ck,ki,ku⟩ := ex
  obtain ⟨b,im,_⟩ := h.imageExists fq K
  have ba : sub b a := by
    intro t tb
    obtain ⟨x,xk,xt⟩ := (im _).mp tb
    obtain ⟨y,xy,ya⟩ := (ia _).mp (ki _ xk)
    exact fq.unique xy xt (fq.typed xt).1 ▸ ya
  obtain ⟨J,jb⟩ := h.inverseExists fq b
  have mj := lift'.2 _ _ _ jb (h.atMass lm (imageSub fq im))
  have kj := inverseSub fq im ck.1 jb
  have le := h.lawMono (h.fullField C) lift'.1 (h.atMass lift'.1 ck.1) mj kj
  exact ⟨K,b,ck,im,ba,ku.imp_right (G.liftSub le)⟩

theorem compactComparison (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (lm : law z w (allY Y) m)
    (ln : law z w (allY Y) n) (lift' : lifted z w C Y q m M) (ay : sub a Y)
    (b : Mass h) (bound : ∀ K u, compact w C K → image q K u → h.score Y m n u ≤ b) :
    h.score Y m n a ≤ b := by
  apply h.compareCuts (h.score Y m n a).ok b.ok
  intro t st
  obtain ⟨p,q',pa,qa,lt⟩ := h.budgetSplit (mass h m a).ok (mass h n (h.remove Y a)).ok
    (Mass.sum _ _) t st
  obtain ⟨K,u,ck,im,ua,pu⟩ := h.imageApprox ad cantor fq lm lift' ay p pa
  have le := h.massMono ln (h.remAnti Y ua) (h.remSub _ _)
  exact G.liftSub (bound _ _ ck im) (h.budgetBound (mass h m u).ok
    (mass h n (h.remove Y u)).ok (Mass.sum _ _) pu (qa.imp_right (G.liftSub le)) lt)

end ZF
end
end IU842
