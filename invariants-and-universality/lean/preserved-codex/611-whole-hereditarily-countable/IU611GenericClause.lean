import IU611GenericLeaves

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

variable {a' : N.obj → Prop}

def Traceable (J : Inclusion N M) (G : N.obj) (a : N.obj → Prop) :=
  ∃ b, ∀ p, N.mem p G → (a p ↔ M.mem (J.up p) b)

omit zn in
theorem traceVisits (J : Inclusion N M) (G : N.obj) (f : M.obj) (mf : M.Map f M.omega g) :
    Traceable J G (Visits J f) := by
  obtain ⟨b,h⟩ := separate (J.up G)
    (P:=fun p => ∃ i w, M.mem i M.omega ∧ M.atPair f i w ∧ M.sub w p)
    (by repeat' foStep)
  refine ⟨b,fun p hp => ?_⟩
  rw [h,and_iff_right (J.mem.mpr hp)]
  constructor
  · rintro ⟨_,hi,l⟩
    exact ⟨_,_,hi,(mf.2 _ hi).2,l⟩
  rintro ⟨_,_,hi,m,l⟩
  rw [(val (graph mf) m).2] at l
  exact ⟨_,hi,l⟩

def Traced (M : Sets.{u}) (g b v s : M.obj) :=
  ∃ p, M.mem p g ∧ M.mem p b ∧ M.atPair v s p

theorem traceHit (a : ∀ p, N.mem p G → (a' p ↔ M.mem (J.up p) b)) (s : N.obj) :
    Hit N G a' (N.atPair V s) ↔ Traced M (J.up G) b (J.up V) (J.up s) := by
  constructor
  · rintro ⟨_,hp,m,k⟩
    exact ⟨_,J.mem.mpr hp,(a _ hp).mp m,J.edge.mpr k⟩
  rintro ⟨_,e,h,k⟩
  obtain ⟨_,hp,rfl⟩ := (J.members _ _).mp e
  exact ⟨_,hp,(a _ hp).mpr h,J.edge.mp k⟩

omit z in
theorem stepTable (m : Meets N G a') (tab : Table N D T L' F H G T V) (hs : N.mem S T) :
    Hit N G a' (N.atPair V S) ↔
    (N.mem S L' ∧ ∃ w, N.atPair F S w ∧ Hit N G a' (fun p => Opposes N G p (ErrorAt N w))) ∨
    (N.mem S H ∧ ∃ i, N.mem i T ∧ Child N D S i ∧ ¬ Hit N G a' (N.atPair V i)) ∨
    (¬ N.mem S L' ∧ ¬ N.mem S H ∧ ∃ i, N.mem i T ∧ Child N D S i ∧ Hit N G a' (N.atPair V i)) := by
  have neg (i) := negHit (B:=N.atPair V i) m (by repeat' foStep)
  constructor
  · rintro ⟨p,hp,l,e⟩
    rcases ((tab.2 _ hs).2 _ hp).mp e with ⟨a,_,k,w⟩|⟨a,i,t,c,w⟩|⟨a,b,i,t,c,w⟩
    · exact .inl ⟨a,_,k,_,hp,l,w⟩
    · exact .inr (.inl ⟨a,i,t,c,(neg i).mp ⟨_,hp,l,w⟩⟩)
    exact .inr (.inr ⟨a,b,i,t,c,_,hp,l,w⟩)
  rintro (⟨a,_,k,_,hp,l,w⟩|⟨a,i,t,c,u⟩|⟨a,b,i,t,c,_,hp,l,w⟩)
  · exact ⟨_,hp,l,((tab.2 _ hs).2 _ hp).mpr (.inl ⟨a,_,k,w⟩)⟩
  · obtain ⟨_,hp,l,w⟩ := (neg i).mpr u
    exact ⟨_,hp,l,((tab.2 _ hs).2 _ hp).mpr (.inr (.inl ⟨a,i,t,c,w⟩))⟩
  exact ⟨_,hp,l,((tab.2 _ hs).2 _ hp).mpr (.inr (.inr ⟨a,b,i,t,c,w⟩))⟩

theorem childTransfer {P : N.obj → Prop} {Q : M.obj → Prop}
    (ih : ∀ i, N.mem i T → Child N D S i → (P i ↔ Q (J.up i))) :
    (∃ i, N.mem i T ∧ Child N D S i ∧ P i) ↔
      ∃ i, M.mem i (J.up T) ∧ Child M (J.up D) (J.up S) i ∧ Q i := by
  constructor
  · rintro ⟨_,a,c,l⟩
    exact ⟨_,J.mem.mpr a,childIff.mpr c,(ih _ a c).mp l⟩
  rintro ⟨_,a,c,l⟩
  obtain ⟨i,b,rfl⟩ := (J.members _ _).mp a
  exact ⟨_,b,childIff.mp c,(ih _ b (childIff.mp c)).mpr l⟩

theorem valueTransfer (m : Meets N G a') (r : Records J G a' x y) (zip : Zip M x y w)
    (tree : SyntaxTree N D T L' F H) (tab : Table N D T L' F H G T V)
    (ev : Evaluation M (J.up D) (J.up T) (J.up L') (J.up F) (J.up H) w v)
    (hs : N.mem S T)
    (ih : ∀ i, N.mem i T → Child N D S i →
      (Hit N G a' (N.atPair V i) ↔ M.mem (J.up i) v)) :
    Hit N G a' (N.atPair V S) ↔ M.mem (J.up S) v := by
  rw [stepTable m tab hs,ev.2 _ (J.mem.mpr hs),J.mem,J.mem]
  refine or_congr (and_congr_right fun e => ?_) (or_congr (and_congr Iff.rfl ?_)
    (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  · have k := tree.2.2.2.2.2.2.2.1
    rw [J.evaluate k e]
    have h := recordsLeaf m r zip (tree.2.2.2.2.2.2.2.2.1 _ e).1
    constructor
    · rintro ⟨_,l,p⟩
      rw [(val k l).2] at p
      exact h.mp p
    exact fun l => ⟨_,k.2 _ e,h.mpr l⟩
  · exact childTransfer (J:=J) (fun _ a b => not_congr (ih _ a b))
  exact childTransfer (J:=J) ih

end IU611.Fusion
