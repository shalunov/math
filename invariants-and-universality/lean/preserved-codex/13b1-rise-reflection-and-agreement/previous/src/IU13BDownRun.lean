import IU13BDownBound

namespace IU13B.ModelBT.Wadge.Projective.Candidate.Down
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU11121.Hull
variable {M : ZFCModel.{0}} {D E F G H I J R S T U V A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

open IU16410.CohenRealization IU13B1.Large

/-! Countable iteration of the least eligible stage. There is no
advance bound supplied for this iteration. The recursion produces the
bound needed to form its own set-sized graph. -/
def History (M : ZFCModel.{0}) (φ : Formula) (o z A f : M.obj) :=
  ∀ i X, M.atPair f i X →
    (i = z ∧ X = A) ∨ ∃ j Y, M.mem j o ∧ i = M.succ j ∧ M.atPair f j Y ∧ Advance M φ Y X

def Reach (M : ZFCModel.{0}) (φ : Formula) (o z A i X : M.obj) :=
  ∃ f, History M φ o z A f ∧ M.atPair f i X

theorem dReach (M : ZFCModel.{0}) (φ : Formula) (o z A i X : Nat) :
    M.D (fun s => Reach M φ (s o) (s z) (s A) (s i) (s X)) := by
  unfold Reach History
  repeat first | apply dAdvance | apply D.succEq | apply D.atPair | apply D.equal |
    apply D.atom | apply D.both | apply D.either | apply D.some | apply D.every | apply D.imp

theorem initial (M : ZFCModel.{0}) (φ : Formula) (A : M.obj) :
    Reach M φ M.omega M.empty A M.empty A := by
  refine ⟨M.singleton (M.ordered M.empty A),?_,(M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  intro i X u
  exact .inl (ordered_inj (M := M) (((M.laws.pair_spec _ _ _).mp u).elim id id))

variable {φ : Formula}

theorem Reach.step (h : Reach M φ M.omega M.empty A i X) (hi : M.mem i M.omega)
    (t : Advance M φ X Y) : Reach M φ M.omega M.empty A (M.succ i) Y := by
  obtain ⟨f,r,e⟩ := h
  refine ⟨M.adjoin f (M.ordered (M.succ i) Y),?_,(M.adjoin_iff _ _ _).mpr (.inr rfl)⟩
  intro j B b
  rcases (M.adjoin_iff _ _ _).mp b with l|l
  · rcases r _ _ l with u|⟨k,Z,hk,q,w,y⟩
    · exact .inl u
    exact .inr ⟨k,Z,hk,q,(M.adjoin_iff _ _ _).mpr (.inl w),y⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) l
  exact .inr ⟨i,X,hi,rfl,(M.adjoin_iff _ _ _).mpr (.inl e),t⟩

theorem reaches (M : ZFCModel.{0}) (φ : Formula) (A : M.obj) :
    ∀ i, M.mem i M.omega → ∃ X, Reach M φ M.omega M.empty A i X := by
  refine M.induct (push M.omega (push M.empty (M.env A)))
    (fun s => ∃ X, Reach M φ (s 1) (s 2) (s 3) (s 0) X)
    (by apply D.some; apply dReach) ⟨_,initial M φ A⟩ ?_
  rintro i hi ⟨X,h⟩
  obtain ⟨Y,t⟩ := advance M φ X
  exact ⟨Y,Reach.step (show Reach M φ M.omega M.empty A i X from h) hi t⟩

theorem Reach.unique (a : Reach M φ M.omega M.empty A i X)
    (b : Reach M φ M.omega M.empty A i Y) (hi : M.mem i M.omega) : X = Y := by
  obtain ⟨f,t,l⟩ := a
  obtain ⟨g,v,k⟩ := b
  obtain ⟨B,d⟩ := M.cut M.omega (push f (M.env g))
    (fun s => ∃ x y, M.atPair (s 1) (s 0) x ∧ M.atPair (s 2) (s 0) y ∧ ¬ x = y)
    (by int16410)
  change ∀ j, M.mem j B ↔ M.mem j M.omega ∧ ∃ x y, M.atPair f j x ∧ M.atPair g j y ∧ ¬x = y at d
  apply Classical.byContradiction
  intro n
  obtain ⟨j,h,m⟩ := M.laws.foundation B (nonempty_set ((d _).mpr ⟨hi,X,Y,l,k,n⟩))
  obtain ⟨_,x,y,q,w,z⟩ := (d _).mp h
  rcases t _ _ q with ⟨rfl,rfl⟩|⟨r,C,hr,rfl,p,a'⟩ <;>
    rcases v _ _ w with ⟨s',rfl⟩|⟨s,D,hs,e,u,b'⟩
  · exact z rfl
  · exact M.succ_ne s e.symm
  · exact M.succ_ne r s'
  obtain rfl := M.succ_inj hr hs e
  have eq : C = D := Classical.byContradiction fun bad =>
    m _ ((M.mem_succ _ _).mpr (.inr rfl)) ((d _).mpr ⟨hr,C,D,p,u,bad⟩)
  subst D
  exact z (a'.unique b')

end IU13B.ModelBT.Wadge.Projective.Candidate.Down
