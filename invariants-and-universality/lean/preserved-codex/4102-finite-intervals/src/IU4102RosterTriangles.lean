import IU4102SplitMonotonicity
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def RosterContains (x p : V) : Prop := ∃ k, val x k p

theorem rosterInclusion {x y : V} :
    RosterSubset x y ↔ ∀ p, RosterContains x p → RosterContains y p :=
  ⟨fun h p ⟨k,kp⟩ => h k p kp,fun h k p kp => h p ⟨k,kp⟩⟩

theorem binaryRoster (H : ZF V) {w p q : V} (hw : omega w)
    (gp : graph p (el w) Bits) (gq : graph q (el w) Bits) :
    ∃ x, RealRoster w x ∧ ∀ r, RosterContains x r ↔ r = p ∨ r = q := by
  obtain ⟨z,zw,zz⟩ := hw.1.1
  obtain ⟨o,ow,so⟩ := hw.1.2 z zw
  obtain ⟨x,gx,ex'⟩ := makeGraph (A := el w) (B := fun t => graph t (el w) Bits)
    H ⟨w,fun _ => Iff.rfl⟩ (fun i t => (i = z ∧ t = p) ∨ (i ≠ z ∧ t = q))
    (ex (both (pairF 1 2 0) (alt (both (.eq 2 3) (.eq 0 4))
      (both (.imp (.eq 2 3) .bot) (.eq 0 5))))) (push z (push p fun _ => q))
    (by intros; simp only [exS,pairS,andS,orS,sat,push,Ne,Not])
    (by rintro _ _ _ (⟨_,rfl⟩|⟨_,rfl⟩); exact gp; exact gq)
    (by
      intro i _
      by_cases iz : i = z
      · exact ⟨p,by intro r; simp [iz]⟩
      · exact ⟨q,by intro r; simp [iz]⟩)
  have zo := succMem so
  have oz : o ≠ z := fun e => zz z (e ▸ zo)
  refine ⟨x,gx,fun r => ⟨?_,?_⟩⟩
  · rintro ⟨k,kr⟩
    exact ((ex' k r).mp kr).2.imp And.right And.right
  · rintro (rfl|rfl)
    · exact ⟨z,(ex' z r).mpr ⟨zw,.inl ⟨rfl,rfl⟩⟩⟩
    · exact ⟨o,(ex' o r).mpr ⟨ow,.inr ⟨oz,rfl⟩⟩⟩

def RosterFork (x y : V) : Prop := ¬ RosterSubset x y ∧ ¬ RosterSubset y x
def RosterStrict (x y : V) : Prop := RosterSubset x y ∧ ¬ RosterSubset y x

/-- Two singleton alphabets, their union, and an outsider. -/
theorem rosterTriangles (H : ZF V) {w : V} (hw : omega w) :
    ∃ x y b d, RealRoster w x ∧ RealRoster w y ∧ RealRoster w b ∧ RealRoster w d ∧
      RosterFork x y ∧ RosterStrict x b ∧ RosterStrict y b ∧ RosterFork x d ∧ RosterFork b d := by
  obtain ⟨z,zw,zz⟩ := hw.1.1
  obtain ⟨o,ow,so⟩ := hw.1.2 z zw
  obtain ⟨v,vw,sv⟩ := hw.1.2 o ow
  obtain ⟨N,g,n⟩ := binaryIndicators H w z o zz so
  obtain ⟨p,np⟩ := total g zw
  obtain ⟨q,nq⟩ := total g ow
  obtain ⟨r,nr⟩ := total g vw
  have zo := succMem so
  have ov := succMem sv
  have zv := (sv z).mpr (.inl zo)
  have pq : p ≠ q := fun e => zz z ((n o z q nq (e ▸ np)) ▸ zo)
  have pr : p ≠ r := fun e => zz z ((n v z r nr (e ▸ np)) ▸ zv)
  have qr : q ≠ r := fun e => noSelfMem H o ((n v o r nr (e ▸ nq)) ▸ ov)
  obtain ⟨x,gx,ex'⟩ := binaryRoster H hw (typed g np).2 (typed g np).2
  obtain ⟨y,gy,ey⟩ := binaryRoster H hw (typed g nq).2 (typed g nq).2
  obtain ⟨b,gb,eb⟩ := binaryRoster H hw (typed g np).2 (typed g nq).2
  obtain ⟨d,gd,ed⟩ := binaryRoster H hw (typed g nr).2 (typed g nr).2
  refine ⟨x,y,b,d,gx,gy,gb,gd,?_⟩
  simp only [RosterFork,RosterStrict,rosterInclusion,ex',ey,eb,ed,or_self,forall_eq]
  exact ⟨⟨pq,Ne.symm pq⟩,⟨.inl trivial,fun h => pq (h q (.inr rfl)).symm⟩,
    ⟨.inr trivial,fun h => pq (h p (.inl rfl))⟩,⟨pr,Ne.symm pr⟩,
    ⟨fun h => pr (h p (.inl rfl)),fun h => h.elim (Ne.symm pr) (Ne.symm qr)⟩⟩

end IU4102.Native
