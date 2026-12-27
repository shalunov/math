import MatchMajority
import MatchTailCost

/-! Isolate the regularity input in the original language of finite tests.
The classifier is one set of assignments at one internal square, and a
single CostCover contains all errors. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} {h : M.Model} {I a D q L X Y k : V}

namespace ArrayData
variable (A : h.ArrayData D q I a)

def WindowTest (X k : V) : Prop :=
  ∃ n K H O, M.E n M.N ∧ M.Cells I n K ∧ M.Sub H (h.space K M.two) ∧
    M.CostCover I (h.space I h.tape) k O ∧
    ∀ w y c, M.App A.draw w y → M.IsFun c K M.two → M.Matches c w →
      (M.E c H ↔ M.E y X) ∨ M.E w O

private theorem one_precision (d : h.Degrees D q L)
    (comp : ∀ y, M.E y Y ↔ M.E y (h.space I D) ∧ ¬ M.E y X)
    (win : A.WindowTest X (M.succ k)) :
    ∃ P, M.CostCover I (h.space I h.tape) k P ∧
      ((∀ x y, M.App A.draw x y → M.E y X ∨ M.E x P) ∨
       (∀ x y, M.App A.draw x y → M.E y Y ∨ M.E x P)) := by
  obtain ⟨n,K,H,O,hn,ck,sh,co,ok⟩ := win
  obtain ⟨B,g,sb,ig,side⟩ := h.match_majority (h.df_space (h.df_cells hn ck)) sh
  obtain ⟨P,cp,ep⟩ := h.cost_open_tail A.subset hn ck sb ig co
  have error (x y) (xy : M.App A.draw x y) (bad : ∀ c, M.E c B → ¬ (M.E c H ↔ M.E y X)) :
      M.E x P := by
    refine (ep _).mpr ⟨(h.app_mem A.draws xy).1,?_⟩
    rintro w hw off ⟨c,cb,cw⟩
    obtain ⟨u,_,wu,_⟩ := A.draws.2 _ hw
    have equal := A.draw_tail d hn xy wu (by
      intro i hi t s xt ws j hj jn
      refine off _ _ hi hj ?_ _ _ xt ws
      intro e
      obtain ⟨i',j',_,_,nj,d'⟩ := (ck _).mp e
      obtain ⟨rfl,rfl⟩ := h.op_inj.mp d'
      exact jn nj)
    subst u
    exact (ok _ _ _ wu (h.space_iff.mp (sb _ cb)) cw).resolve_left (bad c cb)
  refine ⟨P,cp,?_⟩
  rcases side with rfl|diff
  · left
    intro x y xy
    by_cases e : M.E y X
    · exact .inl e
    · exact .inr (error x y xy (fun _ cb t => e (t.mp cb)))
  · right
    intro x y xy
    by_cases e : M.E y X
    · exact .inr (error x y xy (fun _ cb t => ((diff _).mp cb).2 (t.mpr e)))
    · exact .inl ((comp y).mpr ⟨(h.app_mem A.draws xy).2,e⟩)

private theorem decisions (d : h.Degrees D q L)
    (comp : ∀ y, M.E y Y ↔ M.E y (h.space I D) ∧ ¬ M.E y X)
    (test : ∀ k, M.E k M.N → A.WindowTest X k) :
    M.Full I (h.space I h.tape) A.draw X ∨ M.Full I (h.space I h.tape) A.draw Y := by
  by_cases no : ∃ k, M.E k M.N ∧ ¬ ∃ P, M.CostCover I (h.space I h.tape) k P ∧
      ∀ x y, M.App A.draw x y → M.E y X ∨ M.E x P
  · obtain ⟨k,hk,fail⟩ := no
    right
    intro l hl
    obtain ⟨m,hm,km,lm⟩ := h.take_max hk hl
    obtain ⟨P,cp,yes|yes⟩ := A.one_precision d comp (test _ (h.ind.2 _ hm))
    · exact (fail ⟨P,h.cap_weaken hk hm km cp,yes⟩).elim
    refine ⟨P,h.cap_weaken hl hm lm cp,?_⟩
    intro x hx
    obtain ⟨y,_,xy,_⟩ := A.draws.2 _ hx
    exact (yes _ _ xy).imp_left fun u => ⟨y,xy,u⟩
  left
  intro k hk
  have yes : ∃ P, M.CostCover I (h.space I h.tape) k P ∧
      ∀ x y, M.App A.draw x y → M.E y X ∨ M.E x P :=
    Classical.byContradiction fun fail => no ⟨k,hk,fail⟩
  obtain ⟨P,cp,ok⟩ := yes
  refine ⟨P,cp,?_⟩
  intro x hx
  obtain ⟨y,_,xy,_⟩ := A.draws.2 _ hx
  exact (ok _ _ xy).imp_left fun u => ⟨y,xy,u⟩

/-- Exact equivalence with arbitrary-precision approximation of each
internal event of the drawn degree array by one internal square test. -/
theorem zeroOne_iff_window (d : h.Degrees D q L) :
    A.ZeroOne ↔ ∀ X, M.Sub X (h.space I D) → ∀ k, M.E k M.N → A.WindowTest X k := by
  constructor
  · intro dec X sub k hk
    obtain ⟨K,ck⟩ := h.cells_exist I M.zero
    rcases dec X sub with a|⟨Y,b,eq⟩
    · obtain ⟨P,cp,ok⟩ := ((A.full _).mp a).2 k hk
      refine ⟨_,K,_,P,h.ind.1,ck,fun _ e => e,cp,?_⟩
      intro w y c wy fc _
      rcases ok _ (h.app_mem A.draws wy).1 with ⟨u,wu,ux⟩|wp
      · obtain rfl := h.app_unique A.draws wy wu
        exact .inl ⟨fun _ => ux,fun _ => h.space_iff.mpr fc⟩
      · exact .inr wp
    · obtain ⟨P,cp,ok⟩ := ((A.full _).mp b).2 k hk
      refine ⟨_,K,M.zero,P,h.ind.1,ck,fun _ e => (h.empty e).elim,cp,?_⟩
      intro w y c wy _ _
      rcases ok _ (h.app_mem A.draws wy).1 with ⟨u,wu,uy⟩|wp
      · obtain rfl := h.app_unique A.draws wy wu
        exact .inl ⟨fun e => (h.empty e).elim,fun e => (((eq _).mp uy).2 e).elim⟩
      · exact .inr wp
  · intro test X sub
    obtain ⟨Y,eq⟩ := h.sep (h.space I D) (fun y => ¬ M.E y X) (by zf_form)
    rcases A.decisions d eq (test X sub) with pos|neg
    · exact .inl ((A.full X).mpr ⟨sub,pos⟩)
    · exact .inr ⟨Y,(A.full Y).mpr ⟨fun _ e => ((eq _).mp e).1,neg⟩,eq⟩

end ArrayData
end IU872.ZF.Ops.Model
