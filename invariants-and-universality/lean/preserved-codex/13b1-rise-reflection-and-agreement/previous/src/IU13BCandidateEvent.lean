import IU13BCandidateChain

namespace IU13B.ModelBT.Wadge.Projective.Candidate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1500000

open IU13B.ModelBT.Line.Lz
def Event (M : ZFCModel.{0}) (C : M.obj) (P : M.obj → Prop) :=
  ∃ A, M.mem A C ∧ ∀ r, real M r → (M.mem r A ↔ P r)

variable {P Q : M.obj → Prop}

theorem Event.congr (u : Event M C P) (e : ∀ r, real M r → (P r ↔ Q r)) :
    Event M C Q := by
  obtain ⟨A,h,t⟩ := u
  exact ⟨_,h,fun r hr => (t r hr).trans (e r hr)⟩

theorem constant (c : SigmaOn M (M.power M.omega) C) (p : Prop) : Event M C (fun _ => p) := by
  by_cases h : p
  · exact ⟨_,c.full,fun _ t => iff_of_true t h⟩
  exact ⟨_,c.empty,fun _ _ => iff_of_false (M.laws.empty_spec _) h⟩

theorem Event.neg (u : Event M C P) (c : SigmaOn M (M.power M.omega) C) :
    Event M C (fun r => ¬P r) := by
  obtain ⟨A,h,t⟩ := u
  obtain ⟨B,b,j⟩ := c.compl _ h
  exact ⟨_,b,fun r hr => (j r).trans ((and_iff_right hr).trans (not_congr (t _ hr)))⟩

theorem Event.imp (u : Event M C P) (v : Event M C Q) (c : SigmaOn M (M.power M.omega) C) :
    Event M C (fun r => P r → Q r) := by
  obtain ⟨A,h,t⟩ := u.neg c
  obtain ⟨B,b,j⟩ := v
  obtain ⟨D,d,e⟩ := sum_borel c h b
  refine ⟨_,d,fun r hr => (e r).trans ((or_congr (t _ hr) (j _ hr)).trans ?_)⟩
  exact ⟨fun w y => w.elim (fun n => (n y).elim) id,
    fun f => (Classical.em (P r)).elim (fun w => .inr (f w)) .inl⟩

theorem Event.both (u : Event M C P) (v : Event M C Q) (c : SigmaOn M (M.power M.omega) C) :
    Event M C (fun r => P r ∧ Q r) := by
  obtain ⟨A,h,t⟩ := u
  obtain ⟨B,b,j⟩ := v
  obtain ⟨D,d,e⟩ := Line.Dyad.inter_borel c h b
  exact ⟨_,d,fun r hr => (e r).trans (and_congr (t _ hr) (j _ hr))⟩

theorem Event.iff (u : Event M C P) (v : Event M C Q) (c : SigmaOn M (M.power M.omega) C) :
    Event M C (fun r => P r ↔ Q r) :=
  ((u.imp v c).both (v.imp u c) c).congr fun _ _ =>
    ⟨fun z => ⟨z.1,z.2⟩,fun z => ⟨z.mp,z.mpr⟩⟩

/-- A formula for the family is essential. A family of externally
chosen events need not be an internal sequence of Borel sets. -/
def Family (M : ZFCModel.{0}) (P : M.obj → M.obj → Prop) :=
  ∃ L, M.Rel M.omega (M.power M.omega) L P

theorem exists_event (c : SigmaOn M (M.power M.omega) C)
    {P : M.obj → M.obj → Prop} (l : Family M P)
    (u : ∀ i, M.mem i M.omega → Event M C (P i)) :
    Event M C (fun r => ∃ i, M.mem i M.omega ∧ P i r) := by
  obtain ⟨F,f⟩ := l
  obtain ⟨L,v⟩ := M.relate M.omega C (push (M.power M.omega) (M.env F))
    (fun s => ∀ r, M.mem r (s 2) → (M.mem r (s 1) ↔ M.atPair (s 3) (s 0) r)) (by int16410)
  change M.Rel M.omega C L (fun i a => ∀ r, real M r → (M.mem r a ↔ M.atPair F i r)) at v
  obtain ⟨e,m,t⟩ := select v (fun i hi => by
    obtain ⟨a,b,k⟩ := u i hi
    exact ⟨a,b,fun r hr => (k r hr).trans (f.2 _ _ hi hr).symm⟩)
  obtain ⟨A,a,w⟩ := c.union _ m
  exact ⟨_,a,fun r hr => (w r).trans (exists_congr fun i => and_congr_right fun hi =>
    (t i hi r hr).trans (f.2 _ _ hi hr))⟩

theorem every_event (c : SigmaOn M (M.power M.omega) C)
    {P : M.obj → M.obj → Prop} (l : Family M P)
    (u : ∀ i, M.mem i M.omega → Event M C (P i)) :
    Event M C (fun r => ∀ i, M.mem i M.omega → P i r) := by
  obtain ⟨F,f⟩ := l
  obtain ⟨L,v⟩ := M.relate M.omega (M.power M.omega) (M.env F)
    (fun s => ¬M.atPair (s 2) (s 0) (s 1)) (by int16410)
  have neg : Family M (fun i r => ¬P i r) :=
    ⟨L,v.1,fun i r hi hr => (v.2 _ _ hi hr).trans (not_congr (f.2 _ _ hi hr))⟩
  refine ((exists_event c neg (fun _ h => (u _ h).neg c)).neg c).congr ?_
  intro r _
  exact ⟨fun h i hi => Classical.byContradiction fun k => h ⟨i,hi,k⟩,
    fun h ⟨i,hi,n⟩ => n (h i hi)⟩

end IU13B.ModelBT.Wadge.Projective.Candidate
