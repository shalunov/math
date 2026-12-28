import IU13BSafetyUnion

namespace IU13B.ModelBT.Wadge.Safety
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

theorem dichotomy (hp : M.mem p D) (L R : M.obj) :
    (∃ Z f, Trap M D L R Z f ∧ M.mem p Z) ∨ (∃ Y, Safe M D L R Y ∧ M.mem p Y) := by
  obtain ⟨Z,f,z,m⟩ := largest M D L R
  by_cases hx : M.mem p Z
  · exact .inl ⟨Z,f,z,hx⟩
  obtain ⟨Y,h⟩ := M.cut D (M.env Z) (fun s => ¬M.mem (s 0) (s 1)) (by int16410)
  change ∀ x, M.mem x Y ↔ M.mem x D ∧ ¬M.mem x Z at h
  refine .inr ⟨Y,⟨fun _ a => ((h _).mp a).1,?_⟩,(h _).mpr ⟨hp,hx⟩⟩
  intro x l
  obtain ⟨xd,xz⟩ := (h _).mp l
  have add : M.mem x (M.adjoin Z x) := (M.adjoin_iff _ _ _).mpr (.inr rfl)
  constructor
  · apply Classical.byContradiction
    intro no
    refine xz (m _ _ (augment (g := f) z xd
      (fun _ u => (M.adjoin_iff _ _ _).mpr (.inl (z.2.1 _ u))) (fun _ _ => Iff.rfl) ?_) x add)
    intro q hq s
    have e := (s.resolve_left fun u => xz (z.2.1 _ u.1)).2
    exact Classical.byContradiction fun b => no ⟨q,(h _).mpr ⟨hq,b⟩,e⟩
  apply Classical.byContradiction
  intro no
  refine xz (m _ _ (augment (g := M.adjoin f x) z xd ?_ ?_ ?_) x add)
  · intro a ha
    exact (M.adjoin_iff _ _ _).mpr (((M.adjoin_iff _ _ _).mp ha).imp (z.2.1 _) id)
  · intro a ha
    exact (M.adjoin_iff _ _ _).trans (or_iff_left (fun e => xz (e ▸ ha)))
  intro q hq s
  have e := (s.resolve_right fun u => u.1 ((M.adjoin_iff _ _ _).mpr (.inr rfl))).2
  exact Classical.byContradiction fun b => no ⟨q,(h _).mpr ⟨hq,b⟩,e⟩

def Move (M : ZFCModel.{0}) (L R x i p q : M.obj) :=
  (M.mem i x ∧ M.atPair R p q) ∨ (¬M.mem i x ∧ M.atPair L p q)

def Path (M : ZFCModel.{0}) (D L R p x b : M.obj) :=
  M.Map b M.omega D ∧ M.app b M.empty = p ∧
    ∀ i, M.mem i M.omega → Move M L R x i (M.app b i) (M.app b (M.succ i))

theorem obstruct (z : Trap M D L R Z f) (hp : M.mem p Z) (path : Path M D L R p x b)
    (s : ∀ i, M.mem i M.omega → (M.mem i x ↔ M.mem (M.app b i) f)) : False := by
  obtain ⟨B,d⟩ := M.cut Z (M.env b) (fun a => ∃ i, M.atPair (a 1) i (a 0)) (by int16410)
  change ∀ q, M.mem q B ↔ M.mem q Z ∧ ∃ i, M.atPair b i q at d
  have e := path.1.2 _ M.laws.infinity.1.1
  obtain ⟨q,hq,t⟩ := z.2.2.2 B (fun _ u => ((d _).mp u).1)
    ⟨_,(d _).mpr ⟨path.2.1.symm ▸ hp,M.empty,e.2⟩⟩
  obtain ⟨v,i,eq⟩ := (d _).mp hq
  have hi := (pair_domain path.1 eq).1
  have st : Step M L R f q (M.app b (M.succ i)) := by
    rw [←map_at path.1 eq]
    unfold Step
    rw [←s _ hi]
    exact path.2.2 _ hi
  have u := path.1.2 _ (M.laws.infinity.1.2 _ hi)
  exact t _ ((d _).mpr ⟨z.2.2.1 _ _ v u.1 st,_,u.2⟩) st

theorem safe_choices (s : Safe M D L R Y) :
    ∃ f g, M.Map f Y Y ∧ M.Map g Y Y ∧ ∀ p, M.mem p Y →
      M.atPair L p (M.app f p) ∧ M.atPair R p (M.app g p) := by
  obtain ⟨F,t⟩ := M.relate Y Y (M.env L) (fun a => M.atPair (a 2) (a 0) (a 1)) (by int16410)
  obtain ⟨G,k⟩ := M.relate Y Y (M.env R) (fun a => M.atPair (a 2) (a 0) (a 1)) (by int16410)
  obtain ⟨f,m,a⟩ := select t (fun _ h => (s.2 _ h).1)
  obtain ⟨g,n,b⟩ := select k (fun _ h => (s.2 _ h).2)
  exact ⟨f,g,m,n,fun _ h => ⟨a _ h,b _ h⟩⟩

end IU13B.ModelBT.Wadge.Safety
