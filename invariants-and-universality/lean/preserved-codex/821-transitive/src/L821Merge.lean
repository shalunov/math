import L821Positive

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z} {z : ZFModel M}

variable {X Y W : Type} [GameData M X] [GameData M Y] [GameData M W]
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

def reaches (B : Basis) (w : Word) := ∃ v, B v ∧ v.IsPrefix w
def capBasis (B D : Basis) (w : Word) := reaches B w ∧ reaches D w

theorem reaches_mono {B : Basis} {u v : Word} (p : reaches B u) (l : u.IsPrefix v) :
    reaches B v := by
  obtain ⟨w,h,t⟩ := p
  exact ⟨w,h,t.trans l⟩

theorem reaches_at {B : Basis} {x : Tape} {u : Word} (p : reaches B u)
    (h : x ∈ rawCylinder u) : x ∈ basicOpen B := by
  obtain ⟨w,m,t⟩ := p
  exact ⟨w,m,tail_prefix_forces_cylinder t h⟩

theorem cap_open (B D : Basis) : basicOpen (capBasis B D) = basicOpen B ∩ basicOpen D := by
  ext x
  constructor
  · rintro ⟨u,⟨p,q⟩,h⟩
    exact ⟨reaches_at p h,reaches_at q h⟩
  · rintro ⟨⟨u,h,r⟩,⟨v,g,t⟩⟩
    exact ⟨tapePrefix x (max u.length v.length),
      ⟨⟨u,h,head_prefix r (le_max_left _ _)⟩,⟨v,g,head_prefix t (le_max_right _ _)⟩⟩,
      prefix_self_in_rawCylinder _ _⟩

theorem union_open (B D : Basis) :
    basicOpen (fun w => B w ∨ D w) = basicOpen B ∪ basicOpen D := by
  ext x
  constructor
  · rintro ⟨w,h,t⟩
    exact h.elim (fun p => Or.inl ⟨w,p,t⟩) (fun p => Or.inr ⟨w,p,t⟩)
  · rintro (⟨w,h,t⟩|⟨w,h,t⟩)
    · exact ⟨w,Or.inl h,t⟩
    · exact ⟨w,Or.inr h,t⟩

theorem IFun.reaches {B : X → Marked M Word} {u : X → Word} (a : IFun z B) (b : IFun z u) :
    IPred z (fun t => reaches (B t).val (u t)) := by
  let w := IFun.snd z X Word
  exact (((a.up Word).mark w).and (w.prefixOf (b.up Word))).ex

theorem IPred.reaches {P : X × Word → Prop} (h : IPred z P) :
    IPred z (fun d : X × Word => reaches (fun v => P (d.1,v)) d.2) :=
  (h.collect.up Word).reaches (IFun.snd z X Word)

theorem IPred.reach {P : Basis} (h : IPred z P) : IPred z (IU821Internal.reaches P) :=
  (IFun.const z Word (⟨P,h.mem⟩ : Marked M Word)).reaches (IFun.id z Word)

def mergeYes (c d : Piece M) (i : ℕ × Word) :=
  capBasis (fun w => c.2.val (i.1,w)) d.1.val i.2 ∨
  capBasis (fun w => d.2.val (i.1,w)) c.1.val i.2

theorem merge_codes (z : ZFModel M) (c d : Piece M) :
    IPred z (capBasis c.1.val d.1.val) ∧ IPred z (mergeYes c d) := by
  have a : IPred z c.1.val := ⟨c.1.property⟩
  have b : IPred z d.1.val := ⟨d.1.property⟩
  have u : IPred z c.2.val := ⟨c.2.property⟩
  have v : IPred z d.2.val := ⟨d.2.property⟩
  let w := IFun.snd z ℕ Word
  exact ⟨a.reach.and b.reach,(u.reaches.and (b.reach.pull w)).or
    (v.reaches.and (a.reach.pull w))⟩

theorem merge_piece (z : ZFModel M) {c d : Piece M} {R : Z} (a : Works R c)
    (b : Works R d) (dis : Disjoint (onSet c) (onSet d)) :
    ∃ e : Piece M, Works R e ∧ onSet e = onSet c ∪ onSet d := by
  obtain ⟨u,v⟩ := merge_codes z c d
  let e : Piece M := (⟨_,u.mem⟩,⟨_,v.mem⟩)
  have dom : onSet e = onSet c ∪ onSet d := by
    change (basicOpen (capBasis c.1.val d.1.val))ᶜ = _
    rw [cap_open,Set.compl_inter]; rfl
  have bits (i : ℕ) : yesSet e i =
      (yesSet c i ∩ omitSet d) ∪ (yesSet d i ∩ omitSet c) := by
    change basicOpen (fun w => mergeYes c d (i,w)) = _
    unfold mergeYes
    rw [union_open]
    exact congrArg₂ (· ∪ ·) (cap_open (fun w => c.2.val (i,w)) d.1.val) (cap_open (fun w => d.2.val (i,w)) c.1.val)
  refine ⟨e,fun x h => ?_,dom⟩
  rw [dom] at h
  rcases h with s|s
  · have l : x.val ∈ omitSet d := not_not.mp (Set.disjoint_left.mp dis s)
    have m : x.val ∉ omitSet c := s
    obtain ⟨y,r,t⟩ := a x s
    exact ⟨y,r,fun i => by simp [bits,l,m,t]⟩
  · have l : x.val ∈ omitSet c := not_not.mp (Set.disjoint_left.mp dis.symm s)
    have m : x.val ∉ omitSet d := s
    obtain ⟨y,r,t⟩ := b x s
    exact ⟨y,r,fun i => by simp [bits,l,m,t]⟩

end IU821Internal

