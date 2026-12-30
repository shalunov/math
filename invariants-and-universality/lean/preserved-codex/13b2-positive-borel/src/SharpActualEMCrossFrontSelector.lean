import SharpActualEMCrossAtoms
import SharpActualEMCrossFrontMin
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i j K O C E S W Q D F T a b c d n s t p y x u z : V.obj}
  {H : V.obj → Prop} {G : SharpEMDecoder V}

/-- The failure is chosen in the actual order Q. Every lower-rank
comparison uses the full earlier carrier K as its fixed parameters. -/
structure sharpEMCrossEscape (G : SharpEMDecoder V)
    (W K Q T n s t p d a b y : V.obj) : Prop where
  root : V.mem p G.C
  body : V.mem d G.C
  edge : V.atPair G.Bdy p d
  pair : sharpEMCrossPair V W K n s t a b
  yes : V.atPair T p a
  no : ¬ V.atPair T p b
  before : ∀ q u v, V.mem q G.C → V.mem (V.app G.K q) (V.app G.K p) →
    sharpEMCrossPair V W K n s t u v → (V.atPair T q u ↔ V.atPair T q v)
  universal : ∀ e x, V.mem e G.C → V.atPair G.Bdy p e → V.mem x W → sharpEMInst V W T e a x
  named : ∀ e z, V.mem e G.C → V.atPair G.Bdy p e →
    (V.mem z K ∨ ∃ h, V.mem h n ∧ V.app t h = z) → sharpEMInst V W T e b z
  least : sharpEMLeastFailure V W Q T d b y
  outside : ¬ V.mem y K ∧ ∀ h, V.mem h n → V.app t h ≠ y
  fresh : ∀ h, V.mem h V.omega → V.app b h ≠ y
  witness : ∃ u, V.Map u V.omega W ∧ sharpAssignmentPush V b u y ∧ ¬ V.atPair T d u

theorem sharpEMCrossEscape.target (e : sharpEMCrossEscape G W K Q T n s t p d a b y) :
    V.mem y W := e.least.1

theorem sharpEMCrossEscape.failed (e : sharpEMCrossEscape G W K Q T n s t p d a b y) :
    ¬ sharpEMInst V W T d b y := e.least.2.1

theorem sharp_actual_em_cross_oriented (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (f : sharpEMCutFrame V A i K O C E S)
    (g : sharpEMCutFrame V A v W Q D F T) (iy : V.mem i Y) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V W (fun z => V.mem z Y) i n s)
    (lt : sharpEMFrameLater V W (fun z => V.mem z Y) i n t)
    (pc : V.mem p G.C) (ab : sharpEMCrossPair V W K n s t a b)
    (before : ∀ c u v, V.mem c G.C → V.mem (V.app G.K c) (V.app G.K p) →
      sharpEMCrossPair V W K n s t u v → (V.atPair T c u ↔ V.atPair T c v))
    (yes : V.atPair T p a) (no : ¬ V.atPair T p b) :
    ∃ d y, sharpEMCrossEscape G W K Q T n s t p d a b y := by
  obtain ⟨_,_,_,_,_,reader⟩ := sharp_actual_em_slice_reader G g.2
  have kw := sharp_actual_em_cut_sub f g (q.ord iy).2.2.1
  have notClause := fun h => no ((reader.step _ _ pc ab.2.1).mpr h)
  rcases (reader.step _ _ pc ab.1).mp yes with atom|⟨d,e,dc,ec,l,r,imp⟩|⟨tag,all⟩
  · have eq := sharp_actual_em_cross_atoms q iy f nw ls lt ab G.EL G.ER G.ML G.MR G.Mk p
    exact (notClause (.inl (eq.mp atom))).elim
  · have left := before _ _ _ dc (G.decrease _ _ pc dc (.inl l)) ab
    have right := before _ _ _ ec (G.decrease _ _ pc ec (.inr (.inl r))) ab
    exact (notClause (.inr (.inl ⟨d,e,dc,ec,l,r,(imp_congr left right).mp imp⟩))).elim
  · have named (e z : V.obj) (ec : V.mem e G.C) (pe : V.atPair G.Bdy p e)
        (name : V.mem z K ∨ ∃ h, V.mem h n ∧ V.app t h = z) :
        sharpEMInst V W T e b z := by
      have source : ∃ x, V.mem x W ∧ V.mem z W ∧ sharpEMCrossVaries V K n s t x z := by
        rcases name with zk|⟨h,hn,rfl⟩
        · exact ⟨z,kw _ zk,kw _ zk,.inl ⟨rfl,zk⟩⟩
        · exact ⟨_,(ls.1.2 _ hn).1,(lt.1.2 _ hn).1,.inr ⟨h,hn,rfl,rfl⟩⟩
      obtain ⟨x,xw,zw,xz⟩ := source
      obtain ⟨u,um,au,sat⟩ := all e x ec pe xw
      obtain ⟨v,vm,bv⟩ := sharp_assignment_push_exists zw ab.2.1
      have uv := sharp_actual_em_cross_push ab xz um vm au bv
      have row := before _ _ _ ec (G.decrease _ _ pc ec (.inr (.inr pe))) uv
      exact ⟨v,vm,bv,row.mp sat⟩
    apply Classical.byContradiction
    intro none
    apply notClause
    refine .inr (.inr ⟨tag,?_⟩)
    intro d z dc pd zw
    apply Classical.byContradiction
    intro failed
    obtain ⟨y,least⟩ := sharp_actual_em_least_failure G g dc ab.2.1 ⟨z,zw,failed⟩
    have absent := fun name => least.2.1 (named _ _ dc pd name)
    have outside : ¬ V.mem y K ∧ ∀ h, V.mem h n → V.app t h ≠ y :=
      ⟨fun yk => absent (.inl yk),fun h hn hy => absent (.inr ⟨h,hn,hy⟩)⟩
    have fresh (h : V.obj) (hw : V.mem h V.omega) : V.app b h ≠ y := by
      intro hy
      rcases ab.2.2 h hw with ⟨eq,fx⟩|⟨l,ln,_,lt'⟩
      · exact outside.1 (eq.trans hy ▸ fx)
      · exact outside.2 _ ln (lt'.trans hy)
    obtain ⟨u,um,bu⟩ := sharp_assignment_push_exists least.1 ab.2.1
    exact none ⟨d,y,pc,dc,pd,ab,yes,no,before,all,named,least,outside,fresh,
      u,um,bu,fun sat => least.2.1 ⟨u,um,bu,sat⟩⟩

theorem sharp_actual_em_cross_selector (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (f : sharpEMCutFrame V A i K O C E S)
    (g : sharpEMCutFrame V A v W Q D F T) (front : SharpEMFront V Y W i j n s t)
    (bad : ¬ sharpEMCrossFront V W K G.C T n s t) :
    ∃ p d a b y, sharpEMCrossEscape G W K Q T n s t p d a b y ∨
      sharpEMCrossEscape G W K Q T n t s p d b a y := by
  obtain ⟨p,a,b,pc,ab,diff,before⟩ :=
    sharp_actual_em_cross_front_min G front.upper.1 front.lower.1 bad
  by_cases yes : V.atPair T p a
  · have no := fun h => diff ⟨fun _ => h,fun _ => yes⟩
    obtain ⟨d,y,out⟩ := sharp_actual_em_cross_oriented q G f g front.base front.len
      front.upper front.lower pc ab before yes no
    exact ⟨p,d,a,b,y,.inl out⟩
  have bp : V.atPair T p b := Classical.byContradiction fun no => diff (iff_of_false yes no)
  obtain ⟨d,y,out⟩ := sharp_actual_em_cross_oriented q G f g front.base front.len
    front.lower front.upper pc ab.symm (fun c u v cc lt uv =>
      (before c v u cc lt uv.symm).symm) bp yes
  exact ⟨p,d,a,b,y,.inr out⟩

end IU13B2.Dyadic.InternalTree.Loom
