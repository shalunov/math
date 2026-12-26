import ICTail
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A C X Y L K M : V}

def maximizer (z w Y m n a : V) :=
  sub a Y ∧ ∀ b u v, sub b Y → scoreCode z w Y m n b u → scoreCode z w Y m n a v → sub u v

noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem scoreCapEventual (lm : law z w (allY Y) m) (ln : law z w (allY Y) n)
    (ff : fn f (N w) (allY Y)) (ca : capSeq w f a)
    (sh : shrinking f) (ay : sub a Y) {p q : Mass h} (ni : N w i)
    (lo : ∀ j b, sub i j → G f j b → p ≤ h.score Y m n b + q) :
    p ≤ h.score Y m n a + q := by
  have : Nonempty V := ⟨z⟩
  let P := fun j b => (sub i j ∧ G f j b) ∨ (¬sub i j ∧ G f i b)
  obtain ⟨g,fg,pg⟩ := h.assign w P (by fm) (allY Y) (by
    intro j nj
    by_cases ij : sub i j
    · simpa [P,ij] using ff.2 _ nj
    · simpa [P,ij] using ff.2 _ ni)
    (by rintro _ _ _ (⟨_,v⟩|⟨_,v⟩) <;> exact (ff.typed v).2)
  have mono {i j b c : V} (ij : sub i j) (ib : G f i b) (jc : G f j c) : sub c b := by
    rcases h.tri (ff.typed ib).1 (ff.typed jc).1 with lt|rfl|gt
    · exact sh _ _ _ _ lt ib jc
    · rw [ff.unique ib jc (ff.typed jc).1]; exact .refl _
    · exact (h.irreflexive _ (ij _ gt)).elim
  have sg : shrinking g := by
    intro k j b c kj kb jc
    have ss := h.transNat (fg.typed jc).1 _ kj
    rcases ((pg _ _).mp kb).2 with ⟨ik,hb⟩|⟨_,hb⟩ <;>
      rcases ((pg _ _).mp jc).2 with ⟨ij,hc⟩|⟨ij,hc⟩
    · exact mono ss hb hc
    · exact (ij (ik.trans ss)).elim
    · exact mono ij hb hc
    · exact mono (.refl _) hb hc
  have cg : capSeq w g a := by
    intro t
    rw [ca]
    constructor
    · intro all j b nj jb
      rcases ((pg _ _).mp jb).2 with ⟨_,v⟩|⟨_,v⟩
      · exact all j b nj v
      · exact all i b ni v
    · intro all j b nj jb
      by_cases ij : sub i j
      · exact all j b nj ((pg _ _).mpr ⟨nj,.inl ⟨ij,jb⟩⟩)
      have ji : e j i := by
        rcases h.tri ni nj with lt|rfl|gt
        · exact (ij (h.transNat nj _ lt)).elim
        · exact (ij (.refl _)).elim
        · exact gt
      obtain ⟨c,ic⟩ := ff.val ni
      exact sh _ _ _ _ ji jb ic t (all i c ni ((pg _ _).mpr ⟨ni,.inl ⟨.refl _,ic⟩⟩))
  apply h.scoreCap lm ln fg cg sg ay
  intro j b jb
  rcases ((pg _ _).mp jb).2 with ⟨ij,v⟩|⟨_,v⟩
  · exact lo j b ij v
  · exact lo i b (.refl _) v

theorem maximizerIff (lm : law z w (allY Y) m) (ln : law z w (allY Y) n) :
    maximizer z w Y m n a ↔ sub a Y ∧ ∀ b, sub b Y → h.score Y m n b ≤ h.score Y m n a := by
  constructor
  · rintro ⟨ay,best⟩
    exact ⟨ay,fun b by' => best b _ _ by' ((h.scoreIff lm ln by').mpr rfl)
      ((h.scoreIff lm ln ay).mpr rfl)⟩
  · rintro ⟨ay,best⟩
    refine ⟨ay,?_⟩
    intro b u v by' bu av
    rw [(h.scoreIff lm ln by').mp bu,(h.scoreIff lm ln ay).mp av]
    exact best b by'

theorem maximizeLimsup (lm : law z w (allY Y) m) (ln : law z w (allY Y) n)
    (S : Mass h) (ub : ∀ b, sub b Y → h.score Y m n b ≤ S)
    (ff : fn f (N w) (allY Y))
    (near : ∀ (j : NN h) a, G f j.val a → S + j.next.fee ≤ h.score Y m n a + j.fee) :
    ∃ a, limsup w f a ∧ maximizer z w Y m n a := by
  obtain ⟨g,fg,sh,pg⟩ := h.tails ff
  obtain ⟨a,ay,ca⟩ := h.capExists (h.fullField Y) fg
  have li : limsup w f a := by
    intro t
    rw [ca]
    constructor
    · intro all i ni
      obtain ⟨b,ib⟩ := fg.val ni
      exact (pg _ _ ib t).mp (all _ _ ni ib)
    · exact fun all i b ni ib => (pg _ _ ib t).mpr (all i ni)
  have sa : S ≤ h.score Y m n a := by
    apply NN.squeeze
    intro i
    apply h.scoreCapEventual lm ln fg ca sh ay i.nat
    intro j b ij jb
    let l : NN h := ⟨j,(fg.typed jb).1⟩
    have le : l.fee ≤ i.fee := by
      rcases (show i ≤ l from ij).eq_or_lt with eq|lt
      · rw [eq]
      · exact (NN.feeLt lt).le
    exact (h.tailBest lm ln S ub ff near l (pg _ _ jb)).trans (add_le_add le_rfl le)
  exact ⟨a,li,(h.maximizerIff lm ln).mpr ⟨ay,fun b by' => (ub b by').trans sa⟩⟩

theorem hahnCoded (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (rm : rep z w C Y q m)
    (ln : law z w (allY Y) n) :
    ∃ g f a, imageSequence w C Y q g f ∧ limsup w f a ∧ maximizer z w Y m n a := by
  obtain ⟨lm,M,lift'⟩ := (h.rep_iff_lifted ad cantor fq).mp rm
  obtain ⟨S,g,f,seq',ub,near⟩ := h.maximizing ad cantor fq lm ln lift'
  obtain ⟨a,li,ma⟩ := h.maximizeLimsup lm ln S ub seq'.2.1 near
  exact ⟨g,f,a,seq',li,ma⟩
end ZF
end
end IU842
