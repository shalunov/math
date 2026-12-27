import TransSim824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

open Classical
variable {f g pc : M.obj → M.obj} {r p : Program M}
variable {D E A G y z i j S T V : M.obj}

include h
theorem emulate_step (a : program p) (u : closedRun r z G)
    (tp : termMap M pc) (tf : termMap M f) (inj : ∀ x b, nat M x → nat M b → f x = f b → x = b)
    (s : M.sub D M.omega) (tg : termMap M g) (s' : M.sub E M.omega) (il : M.mem i p.len) (nj : nat M j)
    (v : M.mem (M.app p.reg i) D) (different : ∀ k, M.mem k E → g k ≠ f (M.app p.reg i))
    (t : regVec M T) (e : step M y p.op p.reg p.yes p.no i S j T)
    (l : line r (pc i) ⟨M.app p.op i,f (M.app p.reg i),pc (M.app p.yes i),pc (M.app p.no i)⟩)
    (oracle : y = z ∨ M.mem (M.app p.op i) M.two)
    (m : live M G (pc i) V) (d : tapeRep M f D S V) (b : tapeRep M g E A V) :
    ∃ W, live M G (pc j) W ∧ tapeRep M f D T W ∧ tapeRep M g E A W := by
  have ni := (a.2.2.1.2 _ il).1
  have nx := term_nat tf ni
  obtain ⟨W,nw,hg,hw⟩ := change_reg h m.1 nx (t.2 _ ni).1
  have e' (k) (nk : nat M k) (ne : k ≠ f (M.app p.reg i)) := hg k nk ne
  refine ⟨W,u _ _ _ _ m l.1 (term_nat tp nj) nw ?_,?_,?_⟩
  · obtain ⟨_,op,reg,yes,no⟩ := l
    dsimp only at op reg yes no
    dsimp only [step]
    rw [op,reg,yes,no,d _ v,hw]
    refine ⟨e',?_⟩
    rcases e.2 with ⟨k,b',c⟩|⟨k,b'⟩|⟨k,c,b'⟩
    · exact .inl ⟨k,congrArg _ b',c⟩
    · exact .inr (.inl ⟨k,b'.imp (fun w => ⟨w.1,congrArg _ w.2.1,w.2.2⟩)
        (fun w => ⟨w.1,congrArg _ w.2⟩)⟩)
    · obtain rfl := oracle.resolve_right k
      exact .inr (.inr ⟨k,c,b'.imp (fun w => ⟨w.1,congrArg _ w.2⟩) (fun w => ⟨w.1,congrArg _ w.2⟩)⟩)
  · intro k t'
    by_cases ne : k = M.app p.reg i
    · subst k
      exact hw
    rw [hg _ (term_nat tf (s _ t')) (fun r' => ne (inj _ _ (s _ t') ni r')),d _ t',e.1 _ (s _ t') ne]
  intro k t'
  have a' : nat M (g k) := term_nat tg (s' k t')
  rw [hg _ a' (different _ t'),b _ t']

theorem inner_call {p q : Program M} {m n x : M.obj}
    (v : router h p q r m) (u : closedRun r z G) (il : M.mem i p.len)
    (a : live M G (subPC h q i M.empty) V) (d : tapeRep M (outReg h) M.omega A V)
    (ma : regVec M A) (e : M.app V (inReg h M.empty) = n)
    (f : ∀ k, M.mem k m → k ≠ M.empty → M.app V (inReg h k) = M.empty)
    (l : run q x z n) :
    ∃ W, live M G (tagPc h 7 i M.empty) W ∧ M.app W (inReg h M.empty) = M.app x n ∧
      tapeRep M (outReg h) M.omega A W := by
  obtain ⟨k,P,R,B,nk,mp,mr,rows,c,g,o,t,b,j'⟩ := l
  have s := h.zero_le nk
  have ni := h.lt_nat v.left.1 il
  have sm : M.sub m M.omega := fun _ => h.lt_nat v.bound
  have init : tapeRep M (inReg h) m (M.app R M.empty) V := by
    intro j t'
    by_cases r' : j = M.empty
    · subst j
      exact e.trans g.symm
    exact (f _ t' r').trans (o _ (sm _ t') r').symm
  have tp := sub_term h i ni q
  have m' := follow h (reg_in h) (reg_out h) tp sm (fun _ => id) ma nk mp mr rows
    ⟨V,by rw [c]; exact a,init,d⟩
  have last := (h.succ_iff k k).mpr (.inl rfl)
  have run' : ∃ W, live M G (subPC h q i (M.app P k)) W ∧
      tapeRep M (inReg h) m (M.app R k) W ∧ tapeRep M (outReg h) M.omega A W := by
    apply m'
    intro j U jk live' reg' keep
    obtain ⟨li,st⟩ := t _ jk
    have sj := (h.step_le nk (h.lt_nat nk jk)).mpr jk
    refine emulate_step h v.right u tp (reg_in h) (fun _ _ => in_inj h) sm
      (reg_out h) (fun _ => id) li (mp.2 _ sj).1 (v.regs _ li)
      (fun _ t' => bank_ne h t' (sm _ (v.regs _ li))) (rows _ sj) st ?_ (.inl rfl) live' reg' keep
    have t' := v.instructions 6 (by decide) i il _ (.inr li)
    simp only [atMode,fetchNat,li,ite_true] at t'
    rwa [show subPC h q i (M.app P j) = tagPc h 6 i (M.app P j) by rw [subPC,ite_eq_left_of_eq_true _ _ (eq_true li)]]
  obtain ⟨W,a',b',c'⟩ := run'
  simp only [subPC,b,ite_false] at a'
  exact ⟨W,a',(b' _ v.positive).trans j',c'⟩
end Brief824.Degree
