import SharpActualEMQuantifierReturn
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A i j K O C E S W Q D F T d a x l r b : V.obj}

/-- The body is an implication whose antecedent tests the new value
for membership in an earlier assignment slot. -/
def sharpEMGuarded (G : SharpEMDecoder V) (d : V.obj) : Prop :=
  ∃ l r k, V.mem l G.C ∧ V.mem r G.C ∧ V.mem k V.omega ∧
    V.atPair G.Fl d l ∧ V.atPair G.Fr d r ∧
    V.atPair G.ML l V.empty ∧ V.atPair G.MR l (V.succ k)

/-- Each nonempty literal mask has just one leading tag. The other
tags 1, 3 and 6 are the corresponding right edges. -/
private theorem leadingTag {m : V.obj} {p q : Nat} (hm : V.mem m (sharpLiteralMasks V))
    (hp : p ≠ 1 ∧ p ≠ 3 ∧ p ≠ 6) (hq : q ≠ 1 ∧ q ≠ 3 ∧ q ≠ 6)
    (pm : V.mem (sharpTag V p) m) (qm : V.mem (sharpTag V q) m) : p = q := by
  have inj {u v : Nat} (e : sharpTag V u = sharpTag V v) : u = v :=
    Classical.byContradiction fun ne => emCompiler_sharp_distinct_tags V ne e
  have pair {u v : Nat} (right : v = u ∨ v = 1 ∨ v = 3 ∨ v = 6)
      (pp : V.mem (sharpTag V p) (V.pair (sharpTag V u) (sharpTag V v)))
      (qp : V.mem (sharpTag V q) (V.pair (sharpTag V u) (sharpTag V v))) : p = q := by
    have ep := ((V.laws.pair_spec _ _ _).mp pp).imp inj inj
    have eq := ((V.laws.pair_spec _ _ _).mp qp).imp inj inj
    omega
  unfold sharpLiteralMasks at hm
  obtain ⟨X,hX,mx⟩ := (V.laws.union_spec _ _).mp hm
  obtain ⟨Y,hY,xy⟩ := (V.laws.union_spec _ _).mp hX
  rcases (V.laws.pair_spec _ _ _).mp hY with rfl|rfl
  · rcases (V.laws.pair_spec _ _ _).mp xy with rfl|rfl
    · rcases (V.laws.pair_spec _ _ _).mp mx with rfl|rfl
      · exact (V.laws.empty_spec _ pm).elim
      · exact pair (.inr (.inl rfl)) pm qm
    · rcases (V.laws.pair_spec _ _ _).mp mx with rfl|rfl
      · exact pair (.inr (.inr (.inl rfl))) pm qm
      · exact pair (u := 4) (.inl rfl) pm qm
  · have e := ((V.laws.pair_spec _ _ _).mp xy).elim id id
    subst X
    rcases (V.laws.pair_spec _ _ _).mp mx with rfl|rfl
    · exact pair (.inr (.inr (.inr rfl))) pm qm
    · exact pair (u := 7) (.inl rfl) pm qm

/-- The three guards read equality with an old value, membership in
an old value, or membership in a mark contained in the small level. -/
def sharpEMGuardAtom (G : SharpEMDecoder V) (A K l : V.obj) : Prop :=
  (∃ k, V.mem k V.omega ∧ V.atPair G.EL l V.empty ∧ V.atPair G.ER l (V.succ k)) ∨
  (∃ k, V.mem k V.omega ∧ V.atPair G.ML l V.empty ∧ V.atPair G.MR l (V.succ k)) ∨
  (V.sub A K ∧ V.atPair G.Mk l V.empty)

private theorem guardTruth (G : SharpEMDecoder V)
    (g : sharpEMTicketFrame V A W D F T) (lc : V.mem l G.C)
    (tr : V.isTrans K) (gm : V.Map a V.omega K)
    (bm : V.Map b V.omega W) (pb : sharpAssignmentPush V a b x)
    (guard : sharpEMGuardAtom G A K l) (truth : V.atPair T l b) : V.mem x K := by
  obtain ⟨_,_,_,_,_,read⟩ := sharp_actual_em_slice_reader G g
  obtain ⟨_,codes,el,er,ml,mr,mk,fl,_,bd⟩ := G.literal
  obtain ⟨e,w,h,_,_,hw,rfl,_,grammar⟩ := (codes _).mp lc
  obtain ⟨m,hm,slot⟩ := grammar.2 _ hw
  let c := V.ordered (V.ordered e w) h
  have edge {R u : V.obj} {n : Nat}
      (rel : V.Rel G.C V.omega R (sharpRootRead V (sharpTag V n)))
      (ru : V.atPair R c u) : sharpTagAt V e (sharpTag V n) h u :=
    (emCompiler_sharp_literal_root_read V e w h _ u).mp
      ((rel.2 _ _ lc (emCompiler_sharp_rel_bound_cross rel ru).2).mp ru)
  have tag {R u : V.obj} {n : Nat}
      (rel : V.Rel G.C V.omega R (sharpRootRead V (sharpTag V n)))
      (ru : V.atPair R c u) : V.mem (sharpTag V n) m :=
    (slot _ (emCompiler_sharp_tag_natural V n)).mp ⟨u,edge rel ru⟩
  have child {R u : V.obj} {n : Nat}
      (rel : V.Rel G.C G.C R (sharpChildRead V (sharpTag V n)))
      (uc : V.mem u G.C) (ru : V.atPair R c u) : V.mem (sharpTag V n) m := by
    obtain ⟨v,_,rd⟩ := (emCompiler_sharp_literal_child_read V e w h _ u).mp
      ((rel.2 _ _ lc uc).mp ru)
    exact (slot _ (emCompiler_sharp_tag_natural V n)).mp ⟨v,rd⟩
  have one {R u v : V.obj} {n : Nat}
      (rel : V.Rel G.C V.omega R (sharpRootRead V (sharpTag V n)))
      (ru : V.atPair R c u) (rv : V.atPair R c v) : u = v :=
    grammar.1 _ _ _ _ (emCompiler_sharp_tag_natural V n) (edge rel ru) (edge rel rv)
  have head {u : V.obj} (bu : V.atPair b V.empty u) : x = u :=
    (map_at bm pb.1).symm.trans (map_at bm bu)
  have earlier {k v : V.obj} (kw : V.mem k V.omega) (bv : V.atPair b (V.succ k) v) :
      V.mem v K := by
    have kv := (map_at bm (pb.2 _ _ _ kw rfl (gm.2 _ kw).2)).symm.trans (map_at bm bv)
    exact kv ▸ (gm.2 _ kw).1
  have lead : V.mem (sharpTag V 0) m ∨ V.mem (sharpTag V 2) m ∨ V.mem (sharpTag V 4) m := by
    rcases guard with ⟨_,_,le,_⟩|⟨_,_,lm,_⟩|⟨_,lk⟩
    · exact .inl (tag el le)
    · exact .inr (.inl (tag ml lm))
    · exact .inr (.inr (tag mk lk))
  have only (t : Nat) (ht : t ≠ 1 ∧ t ≠ 3 ∧ t ≠ 6) (tm : V.mem (sharpTag V t) m) :
      t = 0 ∨ t = 2 ∨ t = 4 := by
    rcases lead with l0|l2|l4
    · exact .inl (leadingTag hm ht (by decide) tm l0)
    · exact .inr (.inl (leadingTag hm ht (by decide) tm l2))
    · exact .inr (.inr (leadingTag hm ht (by decide) tm l4))
  rcases (read.step _ _ lc bm).mp truth with atom|⟨p,_,pc,_,lp,_,_⟩|⟨⟨p,pc,lp⟩,_⟩
  · rcases atom with ⟨u,v,t,lu,lv,ut,vt⟩|⟨u,v,t,s,lu,lv,ut,vs,ts⟩|⟨u,t,lu,ut,ta⟩
    · rcases guard with ⟨k,kw,le,re⟩|⟨_,_,lm,_⟩|⟨_,lk⟩
      · rw [one el lu le] at ut
        rw [one er lv re] at vt
        exact (head ut).symm ▸ earlier kw vt
      · exact (Nat.zero_ne_add_one _ (leadingTag hm (by decide) (by decide) (tag el lu) (tag ml lm))).elim
      · exact (Nat.zero_ne_add_one _ (leadingTag hm (by decide) (by decide) (tag el lu) (tag mk lk))).elim
    · rcases guard with ⟨_,_,le,_⟩|⟨k,kw,lm,rm⟩|⟨_,lk⟩
      · have bad := leadingTag hm (by decide) (by decide) (tag ml lu) (tag el le)
        omega
      · rw [one ml lu lm] at ut
        rw [one mr lv rm] at vs
        exact (head ut).symm ▸ tr _ (earlier kw vs) _ ts
      · have bad := leadingTag hm (by decide) (by decide) (tag ml lu) (tag mk lk)
        omega
    · rcases guard with ⟨_,_,le,_⟩|⟨_,_,lm,_⟩|⟨ak,lk⟩
      · have bad := leadingTag hm (by decide) (by decide) (tag mk lu) (tag el le)
        omega
      · have bad := leadingTag hm (by decide) (by decide) (tag mk lu) (tag ml lm)
        omega
      · rw [one mk lu lk] at ut
        exact (head ut).symm ▸ ak _ ta
  · have bad := only 5 (by decide) (child fl pc lp)
    omega
  · have bad := only 7 (by decide) (child bd pc lp)
    omega

/-- Failure forces the antecedent to hold, independently of the
consequent, its internal depth, and the size of the two levels. -/
theorem sharp_actual_em_guard_atom_return (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (dc : V.mem d G.C)
    (lc : V.mem l G.C) (rc : V.mem r G.C) (dl : V.atPair G.Fl d l) (dr : V.atPair G.Fr d r)
    (guard : sharpEMGuardAtom G A K l)
    (gm : V.Map a V.omega K) (fail : sharpEMLeastFailure V W Q T d a x) : V.mem x K := by
  obtain ⟨H,hist,last⟩ := sharp_actual_em_order_last f.1.2
  have tr := (sharp_actual_em_history_stages f.1.1 hist i
    ((V.mem_succ _ _).mpr (.inr rfl)) K last).1
  obtain ⟨b,bm,pb⟩ := sharp_assignment_push_exists fail.1 (sharp_em_map_widen gm
    (sharp_actual_em_cut_sub f g ij))
  obtain ⟨_,_,_,_,_,read⟩ := sharp_actual_em_slice_reader G g.2
  refine guardTruth G g.2 lc tr gm bm pb guard (Classical.byContradiction fun no => ?_)
  exact fail.2.1 ⟨b,bm,pb,(read.step _ _ dc bm).mpr
    (.inr (.inl ⟨l,r,lc,rc,dl,dr,fun yes => (no yes).elim⟩))⟩

theorem sharp_actual_em_guarded_return (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (dc : V.mem d G.C) (guarded : sharpEMGuarded G d)
    (gm : V.Map a V.omega K) (fail : sharpEMLeastFailure V W Q T d a x) : V.mem x K := by
  obtain ⟨l,r,k,lc,rc,kw,dl,dr,ml,mr⟩ := guarded
  exact sharp_actual_em_guard_atom_return G f g ij dc lc rc dl dr
    (.inr (.inl ⟨k,kw,ml,mr⟩)) gm fail

end IU13B2.Dyadic.InternalTree.Loom
