import IU885Rows

/-! A compactness and finite-counting substitute for the section step.
Given a conull set P, find r in P for which the section of P on
interleavings with r meets every conull set, all in this same model. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {n m r s U V k : M}

theorem compact_diagonal (P : M → M → Prop)
    (definable : FO (fun e : Unit → M => ∃ n x, IsOP n x (e ()) ∧ P n x))
    (down : ∀ i j x, Sub i j → P j x → P i x)
    (ne : ∀ n, n ∈ₘ ωₘ → ∃ x, Tape x ∧ P n x) :
    ∃ x, Tape x ∧ ∀ n, n ∈ₘ ωₘ → ∃ y, Tape y ∧ Agree n x y ∧ P n y := by
  obtain ⟨R,e⟩ := separation (prod ωₘ (power ωₘ)) (fun z => ∃ n x, IsOP n x z ∧ P n x) definable
  have rule (i x : M) : edge R i x ↔ (i ∈ₘ ωₘ ∧ Tape x) ∧ P i x := by
    rw [edge_iff,e,op_mem,power_spec]
    refine and_congr_right (fun _ => ⟨?_,fun h => ⟨_,_,op_spec.mpr rfl,h⟩⟩)
    rintro ⟨j,y,a,p⟩
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp a)
    exact p
  have h : Decreases R := by
    intro i j x hi _ l t
    obtain ⟨⟨_,u⟩,k⟩ := (rule _ _).mp t
    exact (rule _ _).mpr ⟨⟨hi,u⟩,down _ _ _ l k⟩
  have ex (i : M) (hi : i ∈ₘ ωₘ) : ∃ x, Tape x ∧ edge R i x := by
    obtain ⟨x,t,p⟩ := ne i hi
    exact ⟨x,t,(rule _ _).mpr ⟨⟨hi,t⟩,p⟩⟩
  obtain ⟨x,t,l⟩ := cluster_point R h ex
  refine ⟨x,t,fun n hn => ?_⟩
  obtain ⟨y,u,k,a⟩ := l n hn n hn
  exact ⟨y,u,a,((rule _ _).mp k).2⟩

def Along (U r n : M) := ∃ a m, Tape a ∧ m ∈ₘ ωₘ ∧ Sub n m ∧ Agree n r a ∧ Light U m a

set_option maxHeartbeats 4500000 in
theorem first_coordinate (o : OpenBits ωₘ U) (a : OpenBound ωₘ U (num 1) (num 4))
    (b : OpenBound ωₘ U (num 1) k) (l : Embeds (prod (num 4) (num 4)) k) :
    ∃ r, Tape r ∧ ¬r ∈ₘ U ∧ ∀ n, n ∈ₘ ωₘ → Along U r n := by
  let P := fun n r => ∃ m, m ∈ₘ ωₘ ∧ Sub n m ∧ Light U m r
  have down (i j x : M) (h : Sub i j) (p : P j x) : P i x := by
    obtain ⟨m,hm,k,w⟩ := p
    exact ⟨m,hm,sub_trans h k,w⟩
  have ne (n : M) (hn : n ∈ₘ ωₘ) : ∃ x, Tape x ∧ P n x := by
    obtain ⟨r,t,h⟩ := light_row hn a b l
    exact ⟨r,t,n,hn,sub_self n,h⟩
  obtain ⟨r,t,w⟩ := compact_diagonal P (by iu884_formula) down ne
  refine ⟨r,t,?_,?_⟩
  · intro u
    obtain ⟨n,i,h⟩ := o.prefix u
    obtain ⟨x,_,g,m,_,j,v⟩ := w n i
    exact v.1 fun y hy q => h y hy (g.trans (q.mono j))
  · intro n i
    obtain ⟨x,tx,g,m,hm,j,v⟩ := w n i
    exact ⟨x,m,tx,hm,j,g,v⟩

theorem avoid_finite (hn : n ∈ₘ ωₘ) (p : Light U n r)
    (v : OpenBound ωₘ V (num 1) (num 4)) :
    ∃ s, Tape s ∧ ¬Forced n s V ∧ ¬PairForced n U r s := by
  obtain ⟨_,W,L,P,a,b,e,h⟩ := p
  have w : W = power n := ZF.ext fun i => (a i).trans power_spec.symm
  have z : P = prod (num 4) L := ZF.ext fun i => (b i).trans (prod_spec _ _ i).symm
  rw [w,z] at e
  obtain ⟨A,q,l⟩ := cylinder_cost hn v
  by_contra bad
  apply three_quarters (k_nat n hn).power ⟨∅ₘ,power_spec.mpr (empty_sub _)⟩ q e q
  intro s hs
  by_cases u : Forced n s V
  · exact .inl (l s hs u)
  · have j := power_spec.mp hs
    exact .inr (.inl (h s j (Classical.byContradiction fun m =>
      bad ⟨s,sub_trans j (nat_sub _ hn),u,m⟩)))

def Escape (U V r n s : M) :=
  ¬Forced n s V ∧ ¬PairForced n U r s

theorem escape_down (a : Sub n m) (h : Escape U V r m s) : Escape U V r n s :=
  ⟨fun e => h.1 fun x hx k => e x hx (k.mono a),
   fun e => h.2 fun x y z hx hy l k => e x y z hx hy (l.mono a) (k.mono a)⟩

theorem escape_at (a : Along U r n) (v : OpenBound ωₘ V (num 1) (num 4)) :
    ∃ s, Tape s ∧ Escape U V r n s := by
  obtain ⟨x,m,_,hm,j,g,h⟩ := a
  obtain ⟨s,t,k,l⟩ := avoid_finite hm h v
  refine ⟨s,t,fun e => k fun y hy w => e y hy (w.mono j),?_⟩
  intro p
  exact l fun i y z hi hy q w => p i y z hi hy (g.trans (q.mono j)) (w.mono j)

set_option maxHeartbeats 3500000 in
theorem second_coordinate (o : OpenBits ωₘ U) (v : OpenBits ωₘ V)
    (h : ∀ n, n ∈ₘ ωₘ → Along U r n) (k : OpenBound ωₘ V (num 1) (num 4)) :
    ∃ s z, Tape s ∧ ¬s ∈ₘ V ∧ Interleave r s z ∧ ¬z ∈ₘ U := by
  obtain ⟨s,u,a⟩ := compact_diagonal (Escape U V r) (by iu884_formula)
    (fun _ _ _ => escape_down) (fun n hn => escape_at (h n hn) k)
  obtain ⟨z,p⟩ := interleave_exists r s
  refine ⟨s,z,u,?_,p,?_⟩
  · intro w
    obtain ⟨n,hn,f⟩ := v.prefix w
    obtain ⟨x,_,l,b,_⟩ := a n hn
    exact b fun y hy e => f y hy (l.trans e)
  · intro w
    obtain ⟨n,hn,f⟩ := o.prefix w
    obtain ⟨x,_,l,_,b⟩ := a n hn
    apply b
    intro i j y _ _ e d w'
    let m : Index M := ⟨n,hn⟩
    exact f y w'.1 ((join_agree p w' m e (l.trans d)).mono (low_bound m))

theorem section_meets (P : M → Prop) (h : FairAE ωₘ P) :
    ∃ r, Tape r ∧ P r ∧ ∀ Q : M → Prop, FairAE ωₘ Q →
      ∃ s z, Tape s ∧ Q s ∧ Interleave r s z ∧ P z := by
  obtain ⟨k,_,hk,b⟩ := finite_iff.mp
    ((k_nat (M:=M) _ (num_nat 4)).product (k_nat _ (num_nat 4)))
  obtain ⟨m,hm,l,j⟩ := common_bound hk (num_nat 4)
  obtain ⟨U,o,f,u⟩ := h _ hm
  have cost : OpenBound ωₘ U (num 1) (num 4) :=
    fun _ _ a t d c => ((sub_emb j).mul (self_emb _)).trans (u _ _ a t d c)
  obtain ⟨r,t,r',w⟩ := first_coordinate o cost u (b.emb_rev.trans (sub_emb l))
  refine ⟨r,t,Classical.byContradiction fun p => r' (f _ t p),?_⟩
  intro Q q
  obtain ⟨V,v,e,g⟩ := q _ (num_nat 4)
  obtain ⟨s,z,a,d,x,y⟩ := second_coordinate o v w g
  exact ⟨s,z,a,Classical.byContradiction fun p => d (e _ a p),x,
    Classical.byContradiction fun p => y (f _ x.1 p)⟩

end InvariantsUniversality.Internal884.Q885
