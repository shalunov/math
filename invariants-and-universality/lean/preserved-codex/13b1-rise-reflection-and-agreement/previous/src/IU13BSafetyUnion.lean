import IU13BSafetyRegion

namespace IU13B.ModelBT.Wadge.Safety
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

theorem change_step (e : M.mem p f ↔ M.mem p g) :
    Step M L R f p q ↔ Step M L R g p q :=
  or_congr (and_congr e Iff.rfl) (and_congr (not_congr e) Iff.rfl)

theorem meeting (w : M.WellOrder F r) (s : M.sub B (M.sUnion F)) (ne : ∃ p, M.mem p B) :
    ∃ A X, M.mem A F ∧ (∀ p, M.mem p X ↔ M.mem p B ∧ M.mem p A) ∧
      (∃ p, M.mem p X) ∧ ∀ p, M.mem p X → First M F r p A := by
  obtain ⟨Y,y⟩ := M.cut F (M.env B)
    (fun a => ∃ p, M.mem p (a 1) ∧ M.mem p (a 0)) (by int16410)
  change ∀ A, M.mem A Y ↔ M.mem A F ∧ ∃ p, M.mem p B ∧ M.mem p A at y
  obtain ⟨p,hp⟩ := ne
  obtain ⟨A,ha,v⟩ := (M.laws.union_spec _ _).mp (s _ hp)
  obtain ⟨U,l,min⟩ := w.least Y (fun _ h => ((y _).mp h).1) ⟨A,(y _).mpr ⟨ha,p,hp,v⟩⟩
  obtain ⟨hu,q,m,n⟩ := (y _).mp l
  obtain ⟨X,x⟩ := M.cut B (M.env U) (fun a => M.mem (a 0) (a 1)) (by int16410)
  change ∀ p, M.mem p X ↔ M.mem p B ∧ M.mem p U at x
  refine ⟨U,X,hu,x,⟨q,(x _).mpr ⟨m,n⟩⟩,?_⟩
  intro k hk
  obtain ⟨b,z⟩ := (x _).mp hk
  exact ⟨hu,z,fun V g t => min V ((y _).mpr ⟨g,k,b,t⟩)⟩

theorem largest (M : ZFCModel.{0}) (D L R : M.obj) :
    ∃ Z f, Trap M D L R Z f ∧ ∀ A g, Trap M D L R A g → M.sub A Z := by
  obtain ⟨F,u,d,m,v⟩ := family M D L R
  obtain ⟨r,w,_⟩ := wellorder M F
  obtain ⟨f,h,z⟩ := first_policy w m
  refine ⟨M.sUnion F,f,⟨?_,h,?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨A,t,a⟩ := (M.laws.union_spec _ _).mp hp
    exact (v _ t).1 p a
  · intro p q hp hq step
    obtain ⟨A,l⟩ := first w hp
    exact (M.laws.union_spec _ _).mpr ⟨_,l.1,
      (v _ l.1).2.2.1 _ _ l.2.1 hq ((change_step (z p A l)).mp step)⟩
  · intro B s ne
    obtain ⟨A,X,t,x,n,e⟩ := meeting w s ne
    obtain ⟨p,hp,j⟩ := (v _ t).2.2.2 X (fun _ a => ((x _).mp a).2) n
    refine ⟨p,((x _).mp hp).1,?_⟩
    intro q b st
    have stay := (change_step (z _ _ (e _ hp))).mp st
    obtain ⟨C,c,a⟩ := (M.laws.union_spec _ _).mp (s _ b)
    exact j _ ((x _).mpr ⟨b,(v _ t).2.2.1 _ _ ((x _).mp hp).2 ((v _ c).1 _ a) stay⟩) stay
  intro A g b p hp
  exact (M.laws.union_spec _ _).mpr ⟨A,(d _).mpr ⟨g,b⟩,hp⟩

theorem augment (z : Trap M D L R Z f) (hp : M.mem p D)
    (gsub : M.sub g (M.adjoin Z p)) (keep : ∀ a, M.mem a Z → (M.mem a g ↔ M.mem a f))
    (next : ∀ q, M.mem q D → Step M L R g p q → M.mem q Z) :
    Trap M D L R (M.adjoin Z p) g := by
  refine ⟨?_,gsub,?_,?_⟩
  · intro a ha
    exact ((M.adjoin_iff _ _ _).mp ha).elim (z.1 _) (fun e => e.symm ▸ hp)
  · intro a q ha hq t
    apply (M.adjoin_iff _ _ _).mpr
    left
    rcases (M.adjoin_iff _ _ _).mp ha with h|rfl
    · exact z.2.2.1 _ _ h hq ((change_step (keep _ h)).mp t)
    exact next _ hq t
  intro B s n
  have incl (a) (m : M.mem a B) := ((M.adjoin_iff _ _ _).mp (s _ m)).elim (z.1 _)
    (fun e => e.symm ▸ hp)
  obtain ⟨C,c⟩ := M.cut B (M.env Z) (fun a => M.mem (a 0) (a 1)) (by int16410)
  change ∀ a, M.mem a C ↔ M.mem a B ∧ M.mem a Z at c
  by_cases ne : ∃ a, M.mem a C
  · obtain ⟨a,h,m⟩ := z.2.2.2 C (fun _ u => ((c _).mp u).2) ne
    obtain ⟨b,l⟩ := (c _).mp h
    refine ⟨a,b,?_⟩
    intro q u t
    have step := (change_step (keep a l)).mp t
    exact m q ((c _).mpr ⟨u,z.2.2.1 _ _ l (incl _ u) step⟩) step
  obtain ⟨a,ha⟩ := n
  obtain rfl := ((M.adjoin_iff _ _ _).mp (s _ ha)).resolve_left (fun u => ne ⟨a,(c _).mpr ⟨ha,u⟩⟩)
  exact ⟨_,ha,fun q h t => ne ⟨q,(c _).mpr ⟨h,next _ (incl _ h) t⟩⟩⟩

end IU13B.ModelBT.Wadge.Safety
