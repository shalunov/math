import IU4102ScheduledLimitReadout
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def PlacementStage (Base Mid Limit i U : V) : Prop :=
  (void i ∧ val Base i U) ∨ ((∃ j, succ j i) ∧ val Mid i U) ∨ (lim i ∧ val Limit i U)

def placementStageF (Base Mid Limit i U : Nat) : F :=
  alt (both (voidF i) (valF Base i U)) <|
    alt (both (ex (succF 0 (i+1))) (valF Mid i U)) (both (limF i) (valF Limit i U))

theorem placementStageS (s : Nat → V) (Base Mid Limit i U : Nat) :
    sat (placementStageF Base Mid Limit i U) s ↔ PlacementStage
      (s Base) (s Mid) (s Limit) (s i) (s U) := by
  simp only [placementStageF,PlacementStage,orS,andS,voidS,valS,exS,succS,limS,push]

theorem placementStageTotal (_H : ZF V) {a Base Mid Limit i : V} (ia : i ∈ a)
    (gB : fam Base (fun i => i ∈ a ∧ void i))
    (gM : fam Mid (fun i => i ∈ a ∧ ∃ j, succ j i))
    (gL : fam Limit (fun i => i ∈ a ∧ lim i)) :
    ∃ U, ∀ T, PlacementStage Base Mid Limit i T ↔ T = U := by
  by_cases z : void i
  · obtain ⟨U,e⟩ := gB.2 i ⟨ia,z⟩
    refine ⟨U,fun T => ⟨?_,fun t => .inl ⟨z,(e T).mpr t⟩⟩⟩
    rintro (⟨_,v⟩|⟨⟨j,s⟩,_⟩|⟨l,_⟩)
    · exact (e T).mp v
    · exact (z j (succMem s)).elim
    · exact (l.1 z).elim
  by_cases s : ∃ j, succ j i
  · obtain ⟨U,e⟩ := gM.2 i ⟨ia,s⟩
    refine ⟨U,fun T => ⟨?_,fun t => .inr (.inl ⟨s,(e T).mpr t⟩)⟩⟩
    rintro (⟨v,_⟩|⟨_,v⟩|⟨l,_⟩)
    · exact (z v).elim
    · exact (e T).mp v
    · exact (l.2 s).elim
  · have l : lim i := ⟨z,s⟩
    obtain ⟨U,e⟩ := gL.2 i ⟨ia,l⟩
    refine ⟨U,fun T => ⟨?_,fun t => .inr (.inr ⟨l,(e T).mpr t⟩)⟩⟩
    rintro (⟨v,_⟩|⟨v,_⟩|⟨_,v⟩)
    · exact (z v).elim
    · exact (s v).elim
    · exact (e T).mp v

/-- Joins the three physical stage banks in one actual raw diagram.
Only the middle bank is transformed: logical masks at addressed
levels are uniformly distributed under every physical parent. -/
theorem actualRawPlacement (H : ZF V) {w a L W Base Middle Limit : V}
    (hw : omega w) (lad : ladder w a L) (space : SpacedLadders w a L)
    (word : PhysicalWordBijections w a L W)
    (gB : fam Base (fun i => i ∈ a ∧ void i))
    (gM : fam Middle (fun i => i ∈ a ∧ ∃ j, succ j i))
    (gL : fam Limit (fun i => i ∈ a ∧ lim i))
    (tB : ∀ i f, val Base i f → graph f (el w) (fun x => graph x (el w) Bits))
    (tM : ∀ i f, val Middle i f → graph f (el w) (fun U => sub U w))
    (tL : ∀ i f, val Limit i f → graph f (el w) (fun p => maps p w w)) :
    ∃ Mid Raw, RawAddressData w a Raw ∧
      (∀ i U, val Raw i U ↔ i ∈ a ∧ PlacementStage Base Mid Limit i U) ∧
      ∀ i U, val Raw i U → (∃ j, succ j i) → SuccessorMaskAt w a L W Middle i U := by
  obtain ⟨Mid,gMid,tMid,eMid⟩ := actualSuccessorMaskBank H hw lad space word gM tM
  obtain ⟨Raw,gR,eR⟩ := makeGraph H ⟨a,fun _ => Iff.rfl⟩ (PlacementStage Base Mid Limit)
    (ex (both (pairF 1 2 0) (placementStageF 3 4 5 2 0)))
    (push Base (push Mid fun _ => Limit))
    (by intros; simp only [exS,andS,pairS,placementStageS,push])
    (fun _ _ _ _ => trivial) (fun _ ia => placementStageTotal H ia gB gMid gL)
  have mid (i f : V) (rx : val Raw i f) (s : ∃ j, succ j i) : val Mid i f := by
    obtain ⟨j,sj⟩ := s
    rcases ((eR i f).mp rx).2 with ⟨z,_⟩|⟨_,v⟩|⟨l,_⟩
    · exact (z j (succMem sj)).elim
    · exact v
    · exact (l.2 ⟨j,sj⟩).elim
  refine ⟨Mid,Raw,⟨gR,?_ ,fun i j U v sj => tMid i U (mid i U v ⟨j,sj⟩),?_⟩,eR,
    fun i U v s => ((eMid i U).mp (mid i U v s)).2⟩
  · intro i f rx zi
    rcases ((eR i f).mp rx).2 with ⟨_,v⟩|⟨⟨j,s⟩,_⟩|⟨l,_⟩
    · exact tB i f v
    · exact (zi j (succMem s)).elim
    · exact (l.1 zi).elim
  · intro i f rx li
    rcases ((eR i f).mp rx).2 with ⟨z,_⟩|⟨s,_⟩|⟨_,v⟩
    · exact (li.1 z).elim
    · exact (li.2 s).elim
    · exact tL i f v

end IU4102.Native
