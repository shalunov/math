import IU885Word

/-! A finite averaging argument using internal injections and finite
choice. No external summation over the elements of a model-finite set. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF Column Walsh
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {B W V D U A n k : M}

def RowPacking (W V r f : M) :=
  Functional f ∧ (∀ s t u, edge f s u → edge f t u → s = t) ∧
  ∀ s, s ∈ₘ W → ∃ i y p, i ∈ₘ num 4 ∧ edge V r y ∧ IsOP i y p ∧ edge f s p

def Assemble (g z v : M) :=
  ∃ r s f p i y w, IsOP r s z ∧ edge g r f ∧ edge f s p ∧ IsOP i y p ∧ IsOP r y w ∧ IsOP i w v

theorem assemble_unique {g z v w : M} (h : Selects (RowPacking W V) B g)
    (a : Assemble g z v) (b : Assemble g z w) : v = w := by
  obtain ⟨r,s,f,p,i,y,t,o,e,u,l,c,m⟩ := a
  obtain ⟨r',s',f',p',i',y',t',o',e',u',l',c',m'⟩ := b
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp o).symm.trans (op_spec.mp o'))
  obtain rfl := h.1 _ _ _ e e'
  obtain rfl := (h.2.1 _ _ e).2.1 _ _ _ u u'
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp l).symm.trans (op_spec.mp l'))
  rw [op_spec.mp m,op_spec.mp m',op_spec.mp c,op_spec.mp c']

theorem assemble_inj {g z v w : M} (h : Selects (RowPacking W V) B g)
    (a : Assemble g z v) (b : Assemble g w v) : z = w := by
  obtain ⟨r,s,f,p,i,y,t,o,e,u,l,c,m⟩ := a
  obtain ⟨r',s',f',p',i',y',t',o',e',u',l',c',m'⟩ := b
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp m).symm.trans (op_spec.mp m'))
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp c).symm.trans (op_spec.mp c'))
  obtain rfl := h.1 _ _ _ e e'
  obtain rfl : p = p' := (op_spec.mp l).trans (op_spec.mp l').symm
  obtain rfl := (h.2.1 _ _ e).2.2.1 _ _ _ u u'
  rw [op_spec.mp o,op_spec.mp o']

set_option maxHeartbeats 2000000 in
theorem embed_rows (b : KFin B) (h : ∀ r, r ∈ₘ B → ∃ f, RowPacking W V r f) :
    Embeds (prod B W) (prod (num 4) V) := by
  obtain ⟨g,t⟩ := choose_finite b (RowPacking W V) (by iu884_formula) h
  have ht (z : M) (hz : z ∈ₘ prod B W) : ∃ v, v ∈ₘ prod (num 4) V ∧ Assemble g z v := by
    obtain ⟨r,s,hr,hs,rfl⟩ := prod_elim hz
    obtain ⟨f,e⟩ := t.2.2 _ hr
    obtain ⟨i,y,p,l,d,o,a⟩ := (t.2.1 _ _ e).2.2.2 _ hs
    exact ⟨_,op_mem.mpr ⟨l,edge_iff.mp d⟩,r,s,f,p,i,y,op r y,op_spec.mpr rfl,
      e,a,o,op_spec.mpr rfl,op_spec.mpr rfl⟩
  obtain ⟨_,u,v⟩ := graph_of (Assemble g) (by iu884_formula) ht
    (fun _ _ _ _ => assemble_unique t)
  exact ⟨_,u,fun _ _ _ k l => assemble_inj t ((v _ _).mp k).2 ((v _ _).mp l).2⟩

theorem quarter_row (w : KFin W) (a : Embeds (prod (num 4) A) W)
    (v : Embeds (prod (prod (num 4) (num 4)) V) (prod W W)) (ne : ∃ x, x ∈ₘ W) :
    ∃ r L, r ∈ₘ W ∧ ¬r ∈ₘ A ∧ Embeds (prod (num 4) L) W ∧
      (∀ s, s ∈ₘ W → edge V r s → s ∈ₘ L) := by
  by_contra bad
  obtain ⟨B,j⟩ := separation W (fun r => ¬r ∈ₘ A) (by iu884_formula)
  have b := k_subset w (show Sub B W from fun _ t => ((j _).mp t).1)
  have h (r : M) (u : r ∈ₘ B) : ∃ f, RowPacking W V r f := by
    obtain ⟨L,e⟩ := separation W (fun s => edge V r s) (by iu884_formula)
    rcases compare_finite w (prod (num 4) L) with ⟨f,p,q⟩|v'
    · refine ⟨f,p.2.2,q,?_⟩
      intro s hs
      obtain ⟨z,t⟩ := p.2.1 _ hs
      obtain ⟨i,y,l,o,rfl⟩ := prod_elim (p.val t).2
      exact ⟨i,y,_,l,((e _).mp o).2,op_spec.mpr rfl,t⟩
    · exact (bad ⟨r,L,((j _).mp u).1,((j _).mp u).2,v',
        fun s hs l => (e s).mpr ⟨hs,l⟩⟩).elim
  have l := embed_rows b h
  have d : Embeds (prod (num 4) B) W := by
    apply cancel_right ((k_nat _ (num_nat _)).product b) w ne
    exact (ungroup_prod _ _ _).trans (((self_emb _).mul l).trans
      ((group_prod _ _ _).trans v))
  apply three_quarters w ne a d a
  intro r hr
  by_cases t : r ∈ₘ A
  · exact .inl t
  · exact .inr (.inl ((j r).mpr ⟨hr,t⟩))

def Light (U n r : M) :=
  ¬Forced n r U ∧ ∃ W L P, (∀ s, s ∈ₘ W ↔ Sub s n) ∧ IsProd (num 4) L P ∧
    Embeds P W ∧ ∀ s, Sub s n → PairForced n U r s → s ∈ₘ L

theorem light_row (hn : n ∈ₘ ωₘ) (a : OpenBound ωₘ U (num 1) (num 4))
    (b : OpenBound ωₘ U (num 1) k) (l : Embeds (prod (num 4) (num 4)) k) :
    ∃ r, Tape r ∧ Light U n r := by
  obtain ⟨A,t,u⟩ := cylinder_cost hn a
  obtain ⟨V,d,e⟩ := grid_cost hn b
  obtain ⟨r,L,p,q,c,j⟩ := quarter_row (k_nat n hn).power t
    ((l.mul (self_emb _)).trans d) ⟨∅ₘ,power_spec.mpr (empty_sub _)⟩
  exact ⟨r,sub_trans (power_spec.mp p) (nat_sub _ hn),fun f => q (u r p f),power n,L,_,
    fun _ => power_spec,prod_spec _ _,c,
    fun s hs h => j s (power_spec.mpr hs) (e r s p (power_spec.mpr hs) h)⟩

end InvariantsUniversality.Internal884.Q885
