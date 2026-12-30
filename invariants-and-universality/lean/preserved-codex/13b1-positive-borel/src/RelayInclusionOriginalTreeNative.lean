import RelayInclusionElementaryNative
import RelayAttemptBranchRebaseNative
import IU13B1Lift

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V M : ZFCModel.{0}}

theorem actual_inclusion_nat (e : Inclusion V M) {i : M.obj} (iw : M.mem i M.omega) :
    ∃ a, V.mem a V.omega ∧ e.j a = i := by
  rw [← e.natural] at iw
  exact (e.members _ _).mp iw

theorem actual_inclusion_stage_arrow (e : Inclusion V M) {J : V.obj} {i k f : M.obj}
    (ff : StageArrow M (e.j J) i k f) :
    ∃ a b u, e.j a = i ∧ e.j b = k ∧ e.j u = f ∧ StageArrow V J a b u := by
  obtain ⟨_,rfl,edge⟩ := ff
  obtain ⟨d,u,eq,rfl,du⟩ := actual_inclusion_graph_entry e edge
  have entry : M.atPair (e.j (V.singleton d)) i k := by
    change M.mem (M.ordered i k) (e.j (V.singleton d))
    rw [← eq]
    exact (e.mem _ _).mpr ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  obtain ⟨a,b,rfl,rfl,_⟩ := actual_inclusion_graph_entry e entry
  exact ⟨a,b,u,rfl,rfl,rfl,d,e.inj _ _ (eq.trans (e.ordered _ _).symm),du⟩

theorem actual_inclusion_known_arrow (e : Inclusion V M) {J i k : V.obj} {f : M.obj}
    (ff : StageArrow M (e.j J) (e.j i) (e.j k) f) :
    ∃ u, e.j u = f ∧ StageArrow V J i k u := by
  obtain ⟨a,b,u,ai,bk,rfl,ar⟩ := actual_inclusion_stage_arrow e ff
  obtain rfl := e.inj _ _ ai
  obtain rfl := e.inj _ _ bk
  exact ⟨u,rfl,ar⟩

private theorem included_step (e : Inclusion V M) {O i k : V.obj}
    (a : TreeStep M (e.j O) (e.j i) (e.j k)) : TreeStep V O i k :=
  a.imp (e.inj _ _) (e.graph _ _ _).mp

theorem actual_inclusion_original_tree {L O J F U : V.obj} (e : Inclusion V M)
    (orig : OriginalTreeDiagram V L O J F) (lm : V.Map L V.omega U)
    (trans : ∀ i j k, V.atPair O i j → V.atPair O j k → V.atPair O i k) :
    OriginalTreeDiagram M (e.j L) (e.j O) (e.j J) (e.j F) := by
  constructor
  · intro i iw
    obtain ⟨a,aw,rfl⟩ := actual_inclusion_nat e iw
    rw [lift_app e lm aw]
    exact IU13B1.Large.trans_image e (orig.ranks _ aw)
  · intro i k iw kw ik
    obtain ⟨a,aw,rfl⟩ := actual_inclusion_nat e iw
    obtain ⟨b,bw,rfl⟩ := actual_inclusion_nat e kw
    obtain ⟨f,d,eq,df⟩ := orig.arrow _ _ aw bw (included_step e ik)
    exact ⟨_,_,(congrArg e.j eq).trans (e.ordered _ _),(e.graph _ _ _).mpr df⟩
  · intro i k f iw kw ik ff
    obtain ⟨a,aw,rfl⟩ := actual_inclusion_nat e iw
    obtain ⟨b,bw,rfl⟩ := actual_inclusion_nat e kw
    obtain ⟨u,rfl,uu⟩ := actual_inclusion_known_arrow e ff
    rw [lift_app e lm aw,lift_app e lm bw]
    exact actual_inclusion_elementary e (orig.admissible _ _ _ aw bw (included_step e ik) uu)
  · intro i k f g ff gg
    obtain ⟨a,b,u,rfl,rfl,rfl,uu⟩ := actual_inclusion_stage_arrow e ff
    obtain ⟨v,rfl,vv⟩ := actual_inclusion_known_arrow e gg
    exact congrArg e.j (orig.unique _ _ _ _ uu vv)
  · intro i k l f g h iw kw lw ik kl ff gg hh x xx
    obtain ⟨a,aw,rfl⟩ := actual_inclusion_nat e iw
    obtain ⟨b,bw,rfl⟩ := actual_inclusion_nat e kw
    obtain ⟨c,cw,rfl⟩ := actual_inclusion_nat e lw
    obtain ⟨u,rfl,uu⟩ := actual_inclusion_known_arrow e ff
    obtain ⟨v,rfl,vv⟩ := actual_inclusion_known_arrow e gg
    obtain ⟨w,rfl,ww⟩ := actual_inclusion_known_arrow e hh
    rw [lift_app e lm aw] at xx
    obtain ⟨y,yy,rfl⟩ := (e.members _ _).mp xx
    have ab := included_step e ik
    have bc := included_step e kl
    have um := (orig.admissible _ _ _ aw bw ab uu).1
    have vm := (orig.admissible _ _ _ bw cw bc vv).1
    have co := orig.cocycle _ _ _ _ _ _ aw bw cw ab bc uu vv ww _ yy
    rw [lift_app e um yy,lift_app e vm (um.2 _ yy).1,← co]
    have ac : TreeStep V O a c := by
      rcases ab with rfl|ab
      · exact bc
      rcases bc with rfl|bc
      · exact .inr ab
      exact .inr (trans _ _ _ ab bc)
    exact lift_app e (orig.admissible _ _ _ aw cw ac ww).1 yy
  · intro i k f ff
    obtain ⟨a,b,u,_,_,rfl,uu⟩ := actual_inclusion_stage_arrow e ff
    exact (e.mem _ _).mpr (orig.bound _ _ _ uu)

end IU13B2.Dyadic.InternalTree.Loom
