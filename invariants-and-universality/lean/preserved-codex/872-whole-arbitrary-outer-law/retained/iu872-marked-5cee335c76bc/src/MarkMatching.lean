import MarkComparison

/-! A reduction only. The two alternatives at the end of MarkGap
still require the conditional rigidity and finite-tag arguments. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 4800000
noncomputable section
open ArrayData
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y z t r u v w s p e : V}

/-- All objects in this obstruction come from the same reading.
The marks enumerate representatives of one degree. -/
def MarkGap (D q L : V) :=
  ∃ b f g W F R P H U J Z K,
    h.SingleReading D q L b f g W F ∧ h.Representative D q L b f g W R ∧
    h.DiffuseMap b W R ∧ h.Spread R ∧ h.MissesLower R ∧
    h.Marked W F P ∧ (∀ x y, M.App R x y ↔ M.App P (M.op x M.zero) y) ∧
    h.TaggedRoster W P H ∧ h.MarkIndex U J ∧ h.MarkPairs W f H J Z K ∧
    h.MarkDisperse W P ∧
    (∀ T G a k, M.E k M.N → ∃ O N, h.PrefixCap k h.tape O ∧
      h.MarkSchedule T G H K a O N ∧ h.MarkComparison T G H K a O) ∧
    (∀ r s i l, M.App J (M.op r s) i → M.E l M.N → ∃ w, M.E w M.N ∧
      ∀ m, M.Sub w m → ∀ T G a b' n X Y, h.MarkCells T G H K a b' r m n i X Y →
      ∀ x, M.E x Y → ∃ u v, MarkAt (M:=M) T G H K x b' u v i ∧ M.Same l s v) ∧
    (∀ C, M.Sub C W → ((h.ThinOn C R ↔ h.ThinOn (h.prod C M.N) P) ∧
      (h.ThinOn C R ↔ h.ThinOn (h.prod C M.N) H))) ∧
    (h.MarkEscape W R H J Z K ↔ ¬ h.CommonThin W R) ∧
    ((h.MarkCrowded W R P H J Z K ∧ h.MarkEscape W R H J Z K) ∨
      ∃ C, M.Sub C W ∧ h.TapeFull (fun x => M.E x C) ∧ h.ThinOn C R ∧
        h.ThinOn (h.prod C M.N) P ∧ h.ThinOn (h.prod C M.N) H ∧ h.MarkMiss C b f H J)

namespace ArrayData
variable {h} {I : V} (A : h.ArrayData D q I a) (B : h.ArrayData D q J b)

/-- Even a failing instance has the full reverse implication and a
genuine realizing graph with a unique disjoint table and the parameter
bounds. The missing assertion for that graph is Supports. -/
def MarkFailure (S U L T : V) :=
  (h.ObjectRight S U D q I a J b →
    M.RK (h.prod S (h.space I D)) (h.space J D) T B.law) ∧
  (∃ f K, M.IsFun f (h.prod S (h.space I D)) (h.space J D) ∧
    M.Push (h.prod S (h.space I D)) (h.space J D) T f B.law ∧ ¬ A.Supports J b S U L f ∧
    M.Sub K (h.prod I J) ∧ A.Recorded J S U L f K ∧ M.DisjointRows K ∧
    (∀ i j r v, M.App K i j → M.App a i r → M.App b j v → h.TuringLe r v) ∧
    ∀ H, M.Sub H (h.prod I J) → A.Recorded J S U L f H → H = K) ∧ h.MarkGap D q L
end ArrayData

end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
noncomputable section
open Ops.Model
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y t r u v w s p e : V}


theorem mark_gap (d : z.model.Degrees D q L) (bad : z.model.SingleObstruction D q L) :
    z.model.MarkGap D q L := by
  let h := z.model
  obtain ⟨b,f,g,W,F,s⟩ := bad
  obtain ⟨P,p⟩ := h.marked_graph s.regular
  obtain ⟨R,a,zero⟩ := h.mark_zero d s p
  obtain ⟨H,tag⟩ := h.tagged_roster p
  obtain ⟨U,J,index⟩ := h.mark_index
  obtain ⟨Z,K,pairs⟩ := h.mark_pairs d s p tag index
  have obs := h.representative_map d a
  have crowd := z.mark_crowded_iff d s p a zero tag index pairs
  have thin := fun {C : V} (c : z.ops.Sub C W) => z.mark_thin_equiv d s p tag a zero c
  refine ⟨b,f,g,W,F,R,P,H,U,J,Z,K,s,a,obs,h.diffuse_spread obs,z.diffuse_lower obs,p,
    zero,tag,index,pairs,z.mark_disperse d s p,?_,
    fun _ _ _ _ m n => h.mark_child_control index pairs m n,fun _ c => thin c,
    ⟨h.mark_escape_not_thin s pairs,fun v => h.mark_escape s.regular.sub (crowd.mpr v)⟩,?_⟩
  · intro T G a k hk
    obtain ⟨O,N,co,n⟩ := z.mark_schedule T G H K a hk
    exact ⟨O,N,co,n,h.mark_comparison n⟩
  · by_cases c : h.CommonThin W R
    · obtain ⟨C,cw,full,one⟩ := c
      exact .inr ⟨C,cw,full,one,(thin cw).1.mp one,(thin cw).2.mp one,
        h.mark_miss d s p tag index zero obs cw full⟩
    · exact .inl ⟨crowd.mpr c,h.mark_escape s.regular.sub (crowd.mpr c)⟩

end
end IU872.ZF.ZFAD


namespace IU872.ZF.ZFAD
universe u

theorem matching_marked
    {V : Type u} {E : V → V → Prop} (z : ZFAD E)
    {S U I a J b : V} (uV : z.ops.Ultra S U)
    (hi : z.ops.Sub I z.ops.N) (hj : z.ops.Sub J z.ops.N)
    (ha : z.ops.IsFun a I z.model.tape)
    (hb : z.ops.IsFun b J z.model.tape) :
    z.model.Transfer S U I a J b ∧
    ∀ D q L, z.model.Degrees D q L →
      ∀ (A : z.model.ArrayData D q I a)
        (B : z.model.ArrayData D q J b) (T : V),
        z.model.Tensor S (z.model.space I D) U A.law T →
        z.ops.Ultra (z.model.space I D) A.law ∧
        z.ops.Ultra (z.model.space J D) B.law ∧
        (A.ObjectStatement B S U L T ∨ A.MarkFailure B S U L T) := by
  obtain ⟨transfer,main⟩ := z.matching_readback uV hi hj ha hb
  refine ⟨transfer,?_⟩
  intro D q L d A B T t
  obtain ⟨ua,ub,test⟩ := main D q L d A B T t
  refine ⟨ua,ub,?_⟩
  by_cases yes : A.ObjectStatement B S U L T
  · exact .inl yes
  have rev := z.matching_reverse d A B uV t
  refine .inr ⟨rev,?_,z.mark_gap d (test.resolve_left yes).1⟩
  apply Classical.byContradiction
  intro no
  apply yes
  refine (A.remaining_iff B).mpr ⟨?_,rev⟩
  intro f ff push
  obtain ⟨K,k⟩ := z.matching_table d A B uV t ff push
  exact Classical.byContradiction fun bad => no ⟨f,K,ff,push,bad,k⟩

end IU872.ZF.ZFAD
