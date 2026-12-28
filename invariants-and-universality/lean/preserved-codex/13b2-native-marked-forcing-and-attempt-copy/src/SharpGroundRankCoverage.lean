import SharpGroundCumulative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpCumulativeMember (V : ZFCModel.{0}) (x a : V.obj) : Prop :=
  ∃ y, relativeLast V (sharpPowerStep V) a y ∧ V.mem x y

def sharpLeastCumulative (V : ZFCModel.{0}) (x a : V.obj) : Prop :=
  V.Ordinal a ∧ sharpCumulativeMember V x a ∧ ∀ b, V.mem b a → ¬ sharpCumulativeMember V x b

theorem sharp_cumulative_member_def (V : ZFCModel.{0}) (x a : Nat) :
    V.D (fun s => sharpCumulativeMember V (s x) (s a)) := by
  unfold sharpCumulativeMember
  apply D.some
  exact (relative_last_definable (sharp_power_step_definable V) (a+1) 0).both (D.atom V (x+1) 0)

theorem sharp_least_cumulative_def (V : ZFCModel.{0}) (x a : Nat) :
    V.D (fun s => sharpLeastCumulative V (s x) (s a)) := by
  unfold sharpLeastCumulative
  apply D.both (dRankOrdinal V a)
  apply D.both (sharp_cumulative_member_def V x a)
  apply D.every
  exact (D.atom V 0 (a+1)).imp (sharp_cumulative_member_def V (x+1) 0).neg

theorem sharp_ordinal_trichotomy {a b : V.obj} (oa : V.Ordinal a) (ob : V.Ordinal b) :
    a = b ∨ V.mem a b ∨ V.mem b a := by
  rcases ord_compare oa ob with bA|ab
  · rcases ord_compare ob oa with aB|ba
    · exact .inl (V.laws.ext _ _ fun x => ⟨aB x,bA x⟩)
    · exact .inr (.inr ba)
  · exact .inr (.inl ab)

theorem sharp_least_cumulative_unique {x a b : V.obj}
    (ha : sharpLeastCumulative V x a) (hb : sharpLeastCumulative V x b) : a = b := by
  rcases sharp_ordinal_trichotomy ha.1 hb.1 with e|e|e
  · exact e
  · exact (hb.2.2 _ e ha.2.1).elim
  · exact (ha.2.2 _ e hb.2.1).elim

theorem sharp_least_cumulative_of_member {x a : V.obj}
    (ha : V.Ordinal a) (h : sharpCumulativeMember V x a) :
    ∃ b, sharpLeastCumulative V x b := by
  obtain ⟨F,ff⟩ := V.cut (V.succ a) (V.env x) (fun s => sharpCumulativeMember V (s 1) (s 0))
    (sharp_cumulative_member_def V 1 0)
  change ∀ i, V.mem i F ↔ V.mem i (V.succ a) ∧ sharpCumulativeMember V x i at ff
  obtain ⟨b,bF,min⟩ := V.laws.foundation F (nonempty_set ((ff _).mpr
    ⟨(V.mem_succ _ _).mpr (.inr rfl),h⟩))
  obtain ⟨ba,hold⟩ := (ff b).mp bF
  refine ⟨b,ord_mem (sharp_succ_ordinal ha) ba,hold,?_⟩
  exact fun i hi yes => min i hi ((ff _).mpr ⟨(sharp_succ_ordinal ha).1 _ ba _ hi,yes⟩)

theorem sharp_union_ordinals {A : V.obj} (h : ∀ x, V.mem x A → V.Ordinal x) :
    V.Ordinal (V.sUnion A) := by
  constructor
  · intro x hx y hy
    obtain ⟨a,ha,xa⟩ := (V.laws.union_spec _ _).mp hx
    exact (V.laws.union_spec _ _).mpr ⟨a,ha,(h _ ha).1 _ xa _ hy⟩
  constructor
  · intro x hx
    obtain ⟨a,ha,xa⟩ := (V.laws.union_spec _ _).mp hx
    exact (h _ ha).2.1 _ xa
  · intro x y hx hy
    obtain ⟨a,ha,xa⟩ := (V.laws.union_spec _ _).mp hx
    obtain ⟨b,hb,yb⟩ := (V.laws.union_spec _ _).mp hy
    exact sharp_ordinal_trichotomy (ord_mem (h _ ha) xa) (ord_mem (h _ hb) yb)

/-- Every actual ground set appears at an internal ordinal stage of
the genuine cumulative hierarchy. Replacement collects least stages
for members of one least counterexample; no ambient ranks are used. -/
theorem sharp_ground_cumulative_covers (V : ZFCModel.{0}) (x : V.obj) :
    ∃ a, sharpLeastCumulative V x a := by
  obtain ⟨T,tr,hx⟩ := ground_transitive_cover V x
  obtain ⟨Bad,rd⟩ := V.cut T (V.env x)
    (fun s => ¬ ∃ a, sharpLeastCumulative V (s 0) a)
    (by
      apply D.neg
      apply D.some
      exact sharp_least_cumulative_def V 1 0)
  change ∀ y, V.mem y Bad ↔ V.mem y T ∧ ¬ ∃ a, sharpLeastCumulative V y a at rd
  apply Classical.byContradiction
  intro no
  obtain ⟨z,hz,min⟩ := V.laws.foundation Bad (nonempty_set ((rd _).mpr ⟨hx,no⟩))
  obtain ⟨zt,fail⟩ := (rd _).mp hz
  have old (u : V.obj) (hu : V.mem u z) : ∃ a, sharpLeastCumulative V u a :=
    Classical.byContradiction fun no => min u hu ((rd _).mpr ⟨tr _ zt _ hu,no⟩)
  obtain ⟨φ,sem⟩ := sharp_least_cumulative_def V 1 0
  have ss (i a : V.obj) : φ.holds V.mem (push a (push i (V.env x))) ↔ sharpLeastCumulative V i a :=
    sem (push a (push i (V.env x)))
  obtain ⟨A,aa⟩ := V.laws.replacement φ (V.env x) z (fun u hu => by
    obtain ⟨a,ha⟩ := old _ hu
    exact ⟨a,(ss _ _).mpr ha,fun w hw =>
      sharp_least_cumulative_unique ((ss _ _).mp hw) ha⟩)
  have actual (a : V.obj) : V.mem a A ↔ ∃ u, V.mem u z ∧ sharpLeastCumulative V u a :=
    (aa a).trans (exists_congr fun u => and_congr_right fun _ => ss u a)
  let sup := V.sUnion A
  let b := V.succ sup
  have supOrd : V.Ordinal sup :=
    sharp_union_ordinals (fun a ha => by obtain ⟨_,_,t⟩ := (actual a).mp ha; exact t.1)
  have ob : V.Ordinal b := sharp_succ_ordinal supOrd
  have below (i : V.obj) (hi : V.mem i A) : V.mem i b := by
    obtain ⟨_,_,t⟩ := (actual i).mp hi
    rcases sharp_ordinal_trichotomy t.1 supOrd with e|e|e
    · exact (V.mem_succ _ _).mpr (.inr e)
    · exact (V.mem_succ _ _).mpr (.inl e)
    · exact (not_self ((V.laws.union_spec A sup).mpr ⟨i,hi,e⟩)).elim
  obtain ⟨F,Fh⟩ := sharp_ground_cumulative_exists (sharp_succ_ordinal ob)
  have Fh' := Fh
  obtain ⟨_,W,rfl,m,r⟩ := Fh'
  have inF (i : V.obj) (h : V.mem i b) : V.mem i (V.succ (V.succ b)) :=
    (V.mem_succ _ _).mpr (.inl ((V.mem_succ _ _).mpr (.inl h)))
  have nb : V.mem b (V.succ b) := (V.mem_succ _ _).mpr (.inr rfl)
  have nb' : V.mem b (V.succ (V.succ b)) := (V.mem_succ _ _).mpr (.inl nb)
  have top : V.mem (V.succ b) (V.succ (V.succ b)) := (V.mem_succ _ _).mpr (.inr rfl)
  have belongs (u : V.obj) (hu : V.mem u z) : V.mem u (V.app F b) := by
    obtain ⟨a,ha⟩ := old u hu
    have ab := below a ((actual a).mpr ⟨u,hu,ha⟩)
    obtain ⟨y,⟨K,Kh,ed⟩,uy⟩ := ha.2.1
    have same := relative_history_coherent ha.1 (sharp_succ_ordinal ob)
      (fun _ _ _ p q => p.trans q.symm) Kh Fh _ ((V.mem_succ _ _).mpr (.inr rfl)) (inF _ ab)
    obtain ⟨_,_,rfl,km,_⟩ := Kh
    have ux : V.mem u (V.app F a) := ((map_at km ed).symm.trans same) ▸ uy
    exact (sharp_cumulative_good (sharp_succ_ordinal ob) Fh _ _ (m.2 _ nb').2).2 _ _
      ab (m.2 _ (inF _ ab)).2 _ ux
  have endStep := (r _ _ (m.2 _ top).2).1 _ _ nb rfl (m.2 _ nb').2
  have memTop : V.mem z (V.app F (V.succ b)) :=
    endStep.symm ▸ (V.laws.power_spec _ _).mpr belongs
  exact fail (sharp_least_cumulative_of_member (sharp_succ_ordinal ob)
    ⟨_,⟨F,Fh,(m.2 _ top).2⟩,memTop⟩)

end IU13B2.Dyadic.InternalTree.Loom
