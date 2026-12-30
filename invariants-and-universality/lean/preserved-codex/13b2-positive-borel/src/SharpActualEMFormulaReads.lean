import SharpActualEMFormulaAppend
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom.GuardedCode
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V} {L m n e r i j a A W C E S : V.obj}

/-- Decode the two variable indices even when these are nonstandard. -/
private theorem slots {R : V.obj} {u v t : Nat} (p : Program V G.P L m e r)
    (nw : V.mem n V.omega) (row : BinaryRow V e n u v i j)
    (rel : V.Rel G.C V.omega R (sharpRootRead V (sharpTag V t))) (k : V.obj) :
    V.atPair R (root V e r n) k ↔ (t = u ∧ k = i) ∨ (t = v ∧ k = j) := by
  have nc := p.code nw
  have iff : sharpTagAt V e (sharpTag V t) n k ↔ (t = u ∧ k = i) ∨ (t = v ∧ k = j) := by
    rw [row]
    unfold Entry
    simp only [(emCompiler_sharp_tag_injective V).eq_iff]
  have raw := emCompiler_sharp_literal_root_read V e r n (sharpTag V t) k
  refine ⟨fun h => iff.mp (raw.mp ((rel.2 _ _ nc (emCompiler_sharp_rel_bound_cross rel h).2).mp h)),
    fun h => ?_⟩
  have rd := iff.mpr h
  exact (rel.2 _ _ nc (sharp_tag_index_range p.pairs p.table rd).2.2).mpr (raw.mpr rd)

private theorem atomOnly {u v : Nat} (p : Program V G.P L m e r)
    (nw : V.mem n V.omega) (row : BinaryRow V e n u v i j)
    (hu : u < 5) (hv : v < 5) (frame : sharpEMTicketFrame V A W C E S)
    (am : V.Map a V.omega W) : V.atPair S (root V e r n) a ↔
      sharpAtomic V G.EL G.ER G.ML G.MR G.Mk A (root V e r n) a := by
  have nc := p.code nw
  have no {R k : V.obj} {t : Nat} (ht : 5 ≤ t)
      (rel : V.Rel G.C G.C R (sharpChildRead V (sharpTag V t)))
      (edge : V.atPair R (root V e r n) k) : False := by
    obtain ⟨x,_,rd⟩ := (emCompiler_sharp_literal_child_read V e r n _ _).mp
      ((rel.2 _ _ nc (emCompiler_sharp_rel_bound_cross rel edge).2).mp edge)
    rcases (row _ _).mp rd with ⟨eq,_⟩|⟨eq,_⟩ <;>
      have := emCompiler_sharp_tag_injective V eq <;> omega
  obtain ⟨_,_,_,_,_,_,_,fl,_,bd⟩ := G.literal
  obtain ⟨_,_,_,_,_,read⟩ := sharp_actual_em_slice_reader G frame
  rw [read.step _ _ nc am]
  refine ⟨?_,Or.inl⟩
  rintro (atom|⟨_,_,_,_,left,_,_⟩|⟨⟨_,_,body⟩,_⟩)
  · exact atom
  · exact (no (by decide) fl left).elim
  · exact (no (by decide) bd body).elim

theorem Program.equality (p : Program V G.P L m e r)
    (nw : V.mem n V.omega) (iw : V.mem i V.omega) (jw : V.mem j V.omega)
    (row : BinaryRow V e n 0 1 i j) (frame : sharpEMTicketFrame V A W C E S)
    (am : V.Map a V.omega W) : V.atPair S (root V e r n) a ↔ V.app a i = V.app a j := by
  obtain ⟨_,_,el,er,ml,_,mk,_,_,_⟩ := G.literal
  rw [atomOnly p nw row (by decide) (by decide) frame am]
  constructor
  · rintro (⟨k,l,x,lk,rl,kx,lx⟩|⟨k,_,_,_,lk,_,_,_,_⟩|⟨k,_,lk,_,_⟩)
    · have ki := (slots p nw row el _).mp lk
      have lj := (slots p nw row er _).mp rl
      simp at ki lj
      subst k l
      exact (map_at am kx).trans (map_at am lx).symm
    · have := (slots p nw row ml _).mp lk
      omega
    · have := (slots p nw row mk _).mp lk
      omega
  · exact fun eq => .inl ⟨i,j,_,(slots p nw row el _).mpr (.inl ⟨rfl,rfl⟩),
      (slots p nw row er _).mpr (.inr ⟨rfl,rfl⟩),(am.2 _ iw).2,eq.symm ▸ (am.2 _ jw).2⟩

theorem Program.membership (p : Program V G.P L m e r)
    (nw : V.mem n V.omega) (iw : V.mem i V.omega) (jw : V.mem j V.omega)
    (row : BinaryRow V e n 2 3 i j) (frame : sharpEMTicketFrame V A W C E S)
    (am : V.Map a V.omega W) : V.atPair S (root V e r n) a ↔ V.mem (V.app a i) (V.app a j) := by
  obtain ⟨_,_,el,_,ml,mr,mk,_,_,_⟩ := G.literal
  rw [atomOnly p nw row (by decide) (by decide) frame am]
  constructor
  · rintro (⟨k,_,_,lk,_,_,_⟩|⟨k,l,x,y,lk,rl,kx,ly,xy⟩|⟨k,_,lk,_,_⟩)
    · have := (slots p nw row el _).mp lk
      omega
    · have ki := (slots p nw row ml _).mp lk
      have lj := (slots p nw row mr _).mp rl
      simp at ki lj
      subst k l
      rw [map_at am kx,map_at am ly]
      exact xy
    · have := (slots p nw row mk _).mp lk
      omega
  · exact fun xy => .inr (.inl ⟨i,j,_,_,(slots p nw row ml _).mpr (.inl ⟨rfl,rfl⟩),
      (slots p nw row mr _).mpr (.inr ⟨rfl,rfl⟩),(am.2 _ iw).2,(am.2 _ jw).2,xy⟩)

/-- Read a universal instruction using all pushed assignments. -/
theorem Program.forallAt (p : Program V G.P L m e r)
    (body : sharpTagAt V e (sharpTag V 7) n i) (frame : sharpEMTicketFrame V A W C E S)
    (am : V.Map a V.omega W) : V.atPair S (root V e r n) a ↔
      ∀ y, V.mem y W → ∀ b, V.Map b V.omega W → sharpAssignmentPush V a b y →
        V.atPair S (root V e r i) b := by
  obtain ⟨_,nw,iw⟩ := sharp_tag_index_range p.pairs p.table body
  obtain ⟨_,_,_,_,_,_,_,_,_,bd⟩ := G.literal
  rw [sharp_actual_em_quantifier_clause G frame (p.code nw) (p.code iw) (p.child bd body) am]
  constructor
  · intro all y yw b bm pb
    obtain ⟨h,hm,ph,sat⟩ := all y yw
    exact sharp_assignment_push_unique am hm bm ph pb ▸ sat
  · intro all y yw
    obtain ⟨b,bm,pb⟩ := sharp_assignment_push_exists yw am
    exact ⟨b,bm,pb,all y yw b bm pb⟩

end IU13B2.Dyadic.InternalTree.Loom.GuardedCode
