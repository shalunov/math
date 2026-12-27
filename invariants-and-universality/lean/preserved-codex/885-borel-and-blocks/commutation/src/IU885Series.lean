import IU885Threshold

/-! A simultaneous family of compact lookup pieces. Use the same grid
and successor graph at every precision. The exceptional set is defined
by the failed node predictions themselves, so choosing a sequence of
open outer covers by external choice is unnecessary. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF Column Pieces
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {G C J k f g x K y n U : M}

def Growth (g : M) := MapOn g ωₘ ωₘ ∧
  ∀ x y, edge g x y → Embeds (prod x (num 2)) y

theorem growth (M : Type u) [lang.Structure M] [ZF M] : ∃ g : M, Growth g := by
  have ht (x : M) (hx : x ∈ₘ ωₘ) : ∃ y, y ∈ₘ ωₘ ∧ NextCost x y := by
    obtain ⟨Y,h⟩ := separation ωₘ (Doubles x) (by iu884_formula)
    obtain ⟨m,w,_,a⟩ := twice_cost hx
    have q : m ∈ₘ Y := (h _).mpr ⟨w,_,prod_spec _ _,a⟩
    obtain ⟨u,t,l⟩ := foundation Y (fun z => zero _ (z ▸ q))
    obtain ⟨v,i⟩ := (h _).mp t
    exact ⟨_,v,v,i,fun b o r => l _ o ((h _).mpr ⟨nat_sub _ v _ o,r⟩)⟩
  have hu (x : M) (_ : x ∈ₘ ωₘ) (y z : M) (a : NextCost x y) (b : NextCost x z) : y = z := by
    rcases nat_compare _ a.1 _ b.1 with t|t|t
    · exact (b.2.2 _ t a.2.1).elim
    · exact t
    · exact (a.2.2 _ t b.2.1).elim
  obtain ⟨g,w,e⟩ := graph_of NextCost (by iu884_formula) ht hu
  refine ⟨g,w,fun x y l => ?_⟩
  obtain ⟨D,b,t⟩ := ((e _ _).mp l).2.2.1
  have r : D = prod x (num 2) := ZF.ext fun _ => (b _).trans (prod_spec _ _ _).symm
  exact r ▸ t

theorem schedule_of (h : Growth g) (p : Iter k g f) : Schedule k f := by
  refine ⟨p.1,p.2.1,fun i x y u v => ?_⟩
  obtain ⟨z,w⟩ := h.1.2.1 _ (p.1.val u).2
  obtain rfl := p.1.2.2 _ _ _ v (p.next (p.1.val u).1 u w)
  exact h.2 _ _ w

def Pass (C J f x : M) := ∀ j U n, j ∈ₘ ωₘ → NodeAt C J f j U n → x ∈ₘ U → Forced n x U

theorem pass_closed (a : Readout G C) (J f : M) : PrefixClosed (Pass C J f) := by
  intro x _ b
  obtain ⟨j,d⟩ := not_forall.mp b
  obtain ⟨U,d⟩ := not_forall.mp d
  obtain ⟨n,d⟩ := not_forall.mp d
  obtain ⟨hj,d⟩ := not_imp.mp d
  obtain ⟨p,d⟩ := not_imp.mp d
  obtain ⟨q,l⟩ := not_imp.mp d
  have v := p
  obtain ⟨_,_,_,_,_,_,_,_,_,e,b',r,_,u,w⟩ := p
  obtain ⟨_,⟨_,_,_,o,_,s,t⟩,_⟩ := u _ _ w
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp o).symm.trans (op_spec.mp r))
  obtain ⟨m,hm,z⟩ := (rule_open (real_node a e b') u s).prefix q
  obtain ⟨k,hk,i,j'⟩ := common_bound hm t.1
  refine ⟨k,hk,fun y hy h f' => l ?_⟩
  exact fun _ hw hw' => f' _ _ _ hj v (z y hy (h.mono i)) _ hw ((h.mono j').symm.trans hw')

def Series (G L : M) := MapOn L ωₘ (power (power ωₘ)) ∧
  ∀ k K, edge L k K → PrefixClosed (fun x => x ∈ₘ K) ∧ Lookups G K ∧
    OuterAbove ωₘ (fun x => ¬x ∈ₘ K) (num 1) k

def CanonicalPiece (C J g k K : M) := ∃ f, Iter k g f ∧
  ∀ x, x ∈ₘ K ↔ Tape x ∧ Pass C J f x

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8000 in
theorem series (a : Readout G C) : ∃ L, Series G L := by
  obtain ⟨J,j⟩ := grid_embedding (M:=M) (sub_self ωₘ)
  obtain ⟨g,h⟩ := growth M
  have ht (k : M) (hk : k ∈ₘ ωₘ) : ∃ K, K ∈ₘ power (power ωₘ) ∧ CanonicalPiece C J g k K := by
    obtain ⟨f,p⟩ := iter_exists hk h.1
    obtain ⟨K,e⟩ := separation (power ωₘ) (Pass C J f) (by iu884_formula)
    exact ⟨K,power_spec.mpr fun _ w => ((e _).mp w).1,f,p,
      fun _ => (e _).trans (and_congr_left fun _ => power_spec)⟩
  have hu (k : M) (_ : k ∈ₘ ωₘ) (K V : M)
      (b : CanonicalPiece C J g k K) (c : CanonicalPiece C J g k V) : K = V := by
    obtain ⟨f,p,u⟩ := b
    obtain ⟨f',p',v⟩ := c
    have r : f = f' := Machine.graph_same p.1 p'.1
      (fun i _ e => p.agree p' h.1 _ (p.1.val e).1 _ e)
    subst f'
    exact ZF.ext fun x => (u x).trans (v x).symm
  obtain ⟨L,w,e⟩ := graph_of (CanonicalPiece C J g) (by iu884_formula) ht hu
  refine ⟨L,w,fun k K q => ?_⟩
  obtain ⟨_,f,p,b⟩ := (e _ _).mp q
  have s := schedule_of h p
  obtain ⟨W,z,r⟩ := code_loss a j s
  have cl : PrefixClosed (fun x => x ∈ₘ K) := by
    intro x hx m
    obtain ⟨n,hn,d⟩ := pass_closed a J f x hx (fun u => m ((b _).mpr ⟨hx,u⟩))
    exact ⟨n,hn,fun y hy c t => d y hy c ((b _).mp t).2⟩
  have kt := power_spec.mp (w.val q).2
  obtain ⟨o,c⟩ := (budget_iff _ _).mp z
  obtain ⟨V,v⟩ := separation (power ωₘ) (fun x => ¬x ∈ₘ K) (by iu884_formula)
  have u : Accurate C J f V := by
    intro i U n x hi h' xU i'
    have saved := h'
    obtain ⟨_,_,_,_,_,_,_,_,_,e',r',r'',_,u',v'⟩ := h'
    obtain ⟨_,⟨_,_,_,o',_,s',_⟩,_⟩ := u' _ _ v'
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp o').symm.trans (op_spec.mp r''))
    have t := (rule_open (real_node a e' r') u' s').1 _ xU
    exact ((b _).mp (Classical.byContradiction fun z' => i' ((v _).mpr ⟨t,z'⟩))).2 _ _ _ hi
      saved xU
  have d := continuous_codes a j s u kt (fun _ x y => ((v _).mp y).2 x)
  refine ⟨cl,finite_read kt cl ((Column.readout_continuous a kt).mp d),W,o,?_,c⟩
  exact fun x hx b' => Classical.byContradiction fun z' => b' ((b _).mpr
    ⟨hx,fun _ _ _ i t y => r _ _ _ _ i t y z'⟩)

end InvariantsUniversality.Internal884.Q885
