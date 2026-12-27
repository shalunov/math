import TransClean824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

open Classical
variable {r : Program M} {G z i v j a b c d e : M.obj}

include h
theorem spread_two (u : closedRun r z G) (l : line r i ⟨M.one,a,j,d⟩)
    (first : line r d ⟨M.empty,b,e,e⟩) (second : line r e ⟨M.empty,c,i,i⟩)
    (ni : nat M i) (nj : nat M j) (nd : nat M d) (ne : nat M e)
    (na : nat M a) (nb : nat M b) (nc : nat M c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (v' : live M G i v) (w : M.app v b = M.empty) (s : M.app v c = M.empty) :
    ∃ T, live M G j T ∧ M.app T a = M.empty ∧ M.app T b = M.app v a ∧
      M.app T c = M.app v a ∧ fixedAway M v T a b c := by
  refine spread h u l nj na nb nc v' w s ?_
  intro S x y nx _ t f g k
  obtain ⟨U,m,p,q⟩ := dec_pos h u l nd na t nx f
  obtain ⟨V,n,r,l'⟩ := inc_cell h u first ne nb m
  obtain ⟨W,o,r',l''⟩ := inc_cell h u second ni nc n
  refine ⟨W,o,?_,?_,?_,fun j nj a' b' c' =>
    (l'' _ nj c').trans ((l' _ nj b').trans (q _ nj a'))⟩
  · rw [l'' a na ac,l' a na ab,p]
  · rw [l'' b nb bc,r,q b nb ab.symm,g]
  · rw [r',l' c nc bc.symm,q c nc ac.symm,k]

theorem spread_one (u : closedRun r z G) (l : line r i ⟨M.one,a,j,d⟩)
    (first : line r d ⟨M.empty,b,i,i⟩)
    (ni : nat M i) (nj : nat M j) (nd : nat M d) (na : nat M a) (nb : nat M b)
    (ab : a ≠ b) (v' : live M G i v) (w : M.app v b = M.empty) :
    ∃ T, live M G j T ∧ M.app T a = M.empty ∧ M.app T b = M.app v a ∧
      M.app T b = M.app v a ∧ fixedAway M v T a b b := by
  refine spread h u l nj na nb nb v' w w ?_
  intro S x y nx _ t f g _
  obtain ⟨U,m,p,q⟩ := dec_pos h u l nd na t nx f
  obtain ⟨V,n,r,l'⟩ := inc_cell h u first ni nb m
  have s : M.app V b = M.succ y := by rw [r,q b nb ab.symm,g]
  exact ⟨V,n,(l' a na ab).trans p,s,s,fun _ nk a' b' _ => (l' _ nk b').trans (q _ nk a')⟩

theorem copy_input {p q : Program M} {m A V : M.obj}
    (v : router h p q r m) (u : closedRun r z G)
    (il : M.mem i p.len) (t : live M G (tagPc h 1 i m) V)
    (w : tapeRep M (outReg h) M.omega A V) (g : M.app V (scratchReg h) = M.empty)
    (s : resetPrefix M (inReg h) m V) :
    ∃ T, live M G (subPC h q i M.empty) T ∧ tapeRep M (outReg h) M.omega A T ∧
      M.app T (inReg h M.empty) = M.app A (M.app p.reg i) ∧
      ∀ k, M.mem k m → k ≠ M.empty → M.app T (inReg h k) = M.empty := by
  have ni := h.lt_nat v.left.1 il
  have na := (v.left.2.2.1.2 i il).1
  have a := route_end h v il
  have b := route_fixed h v il 2 (by decide)
  have c := route_fixed h v il 3 (by decide)
  have d := route_fixed h v il 4 (by decide)
  have e := route_fixed h v il 5 (by decide)
  simp only [atMode,fetchNat,il,ite_true,h.no_loop m,ite_false] at a b c d e
  obtain ⟨W,r',p₀,p₁,p₂,h₁⟩ := spread_two h u a b c
    (tagNat h ..) (tagNat h ..) (tagNat h ..) (tagNat h ..)
    (pc_nat h ..) (pc_nat h ..) (pc_nat h ..)
    (bank_ne h na h.zero_nat) (tmp_out h na) (tmp_in h h.zero_nat)
    t (s _ v.positive) g
  obtain ⟨T,r'',_,q₀,_,h₂⟩ := spread_one h u d e (tagNat h ..)
    (term_nat (sub_term h i ni q) h.zero_nat) (tagNat h ..) (pc_nat h ..)
    (pc_nat h ..) (tmp_out h na).symm r' p₀
  refine ⟨T,r'',?_,?_,?_⟩
  · intro k nk
    by_cases eq : k = M.app p.reg i
    · rw [eq,q₀,p₂,w _ na]
    have e' := fun t => eq (out_inj h nk na t)
    rw [h₂ (outReg h k) (pc_nat h ..) (tmp_out h nk) e' e',
      h₁ (outReg h k) (pc_nat h ..) e' (bank_ne h nk h.zero_nat) (tmp_out h nk),w _ nk]
  · have v' := (bank_ne h na h.zero_nat).symm
    rw [h₂ (inReg h M.empty) (pc_nat h ..) (tmp_in h h.zero_nat) v' v',p₁,w _ na]
  intro k km nz
  have nk := h.lt_nat v.bound km
  have v' := (bank_ne h na nk).symm
  rw [h₂ (inReg h k) (pc_nat h ..) (tmp_in h nk) v' v',
    h₁ (inReg h k) (pc_nat h ..) v' (fun t => nz (in_inj h nk h.zero_nat t)) (tmp_in h nk),s _ km]
end Brief824.Degree
