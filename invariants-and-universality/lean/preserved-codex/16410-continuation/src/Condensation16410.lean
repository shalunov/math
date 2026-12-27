import ClassSets16410
/-! Reduction of GCH to the ordinal height bound on individual subsets.
The rank bound is a remaining condensation problem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel
variable {M : ZFCModel.{0}} {a b : M.obj}

theorem next_with_power (ha : M.InfiniteCard a) :
    ∃ b, M.Next a b ∧ M.AtMost b (M.power a) := by
  obtain ⟨j,oj,r⟩ := M.laws.choice (M.power a)
  obtain ⟨c,h,q,_⟩ := initial oj
  have l : M.mem a c := by
    have z : ¬M.sub c a := fun t => M.cantor a
      (ZFCModel.trans (small_of_equinum r) (ZFCModel.trans (small_of_equinum q) (sub_bound t)))
    rcases compare_ord ha.1.1 h.1 with e|p|p
    · subst c;exact (z fun _ m => m).elim
    · exact p
    exact (z (ha.1.1.1 _ p)).elim
  have d : DP (singleC M) (fun i => M.Card i ∧ M.mem a i) := by
    unfold Sets.Card
    refine DP.both (DP.both (ord_df (DF.input M)) ?_) (DP.mem (DF.const _ a) (DF.input M))
    apply DP.every
    exact (DP.mem (DF.here _) DF.input1).imp (DP.equi (DF.here _) DF.input1).neg
  obtain ⟨b,⟨o,⟨n,s⟩,m⟩,_⟩ := least_ord d ⟨c,h.1,h,l⟩
  have v (i) (t : M.Card i) (k : M.mem a i) : b=i ∨ M.mem b i := by
    rcases compare_ord o t.1 with e|u|u
    · exact .inl e
    · exact .inr u
    exact (m i u ⟨t,k⟩).elim
  have sub : M.sub b c := (v c h l).elim (fun e => e.symm ▸
    (show M.sub c c from fun _ w => w)) (h.1.1 _)
  exact ⟨_,⟨n,s,v⟩,ZFCModel.trans (sub_bound sub) (ZFCModel.trans (sym_bound q) (sym_bound r))⟩

theorem gch_of_height (M : ZFCModel.{0})
    (rank : ∀ a, M.InfiniteCard a → ∀ x, M.sub x a →
      ∃ i, M.Ordinal i ∧ M.AtMost i a ∧ M.mem x (L M i)) : M.GCH := by
  intro k hk
  obtain ⟨b,n,w⟩ := next_with_power hk
  have h : M.InfiniteCard b := ⟨n.1,.inr (hk.2.elim (fun e => e ▸ n.2.1) (n.1.1.1 _ n.2.1 _))⟩
  have v : M.sub (M.power k) (L M b) := by
    intro x m
    obtain ⟨i,o,p,t⟩ := rank k hk x ((M.laws.power_spec _ _).mp m)
    have no : ¬ M.sub b i := fun u => smaller n.1 n.2.1 (ZFCModel.trans (sub_bound u) p)
    rcases compare_ord o n.1.1 with e|u|u
    · subst i; exact (no fun _ l => l).elim
    · exact L_subset o n.1.1 (n.1.1.1 _ u) _ t
    exact (no (o.1 _ u)).elim
  exact ⟨_,n,antisymm (ZFCModel.trans (sub_bound v) (L_bound n.1.1 h (M.refl_bound _))) w⟩
end IU16410.Construct
