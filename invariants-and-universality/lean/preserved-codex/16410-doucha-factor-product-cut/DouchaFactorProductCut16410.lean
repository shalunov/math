import DouchaPairedBudget16410
import InternalDouchaCutLaws16410
import DouchaTapeRevalidation16410

/-! The one-factor model-finite product cut used by Slutsky 5.6.
The invariant applies to the original coded budget at every prefix;
the length-zero case uses the literal diagonal rather than Radius(0). -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option maxRecDepth 15000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem metric_product_cut {G : GroupCode M} {d x y a b : M.obj}
    (D : MetricCuts G d)
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier)
    (ha : M.mem a G.carrier) (hb : M.mem b G.carrier)
    (q r s : Radius M) (sum : q.sum r s)
    (xy : q.small d x y) (ab : r.small d a b) :
    s.small d (G.prod x a) (G.prod y b) :=
  D.triangle (G.prod x a) (G.prod y a) (G.prod y b)
    (product_mem G hx ha) (product_mem G hy ha) (product_mem G hy hb) q r s sum
    ((D.right a x y ha hx hy q).mp xy) ((D.left y a b hy ha hb r).mp ab)

def RawAccumulatedCut (M : ZFCModel.{0})
    (d z one omega j x y budget : M.obj) : Prop :=
  (j = z ∧ x = y ∧ budget = M.ordered z one) ∨
    (j ≠ z ∧ ∃ a b, budget = M.ordered a b ∧ IsRadius M omega z a b ∧ CutTest M d x y a b)

theorem dRawAccumulatedCut (M : ZFCModel.{0}) (d z one omega j x y budget : Nat) :
    M.D (fun e => RawAccumulatedCut M (e d) (e z) (e one) (e omega)
      (e j) (e x) (e y) (e budget)) := by
  unfold RawAccumulatedCut
  exact ((D.equal M j z).both ((D.equal M x y).both (D.orderedEq M budget z one))).either
    ((D.equal M j z).neg.both
    (D.some (D.some ((D.orderedEq M (budget+2) 1 0).both
      ((dIsRadius M (omega+2) (z+2) 1 0).both (dCutTest M (d+2) (x+2) (y+2) 1 0))))))

private theorem positive_budget_not_zero {a b : M.obj}
    (h : IsRadius M M.omega M.empty a b) :
    M.ordered a b ≠ M.ordered M.empty M.one :=
  fun eq => h.2.2.1 (ordered_inj eq).1

theorem factor_cut_prefix_budget {G : GroupCode M}
    {d n α ζ p q cost Q totals : M.obj}
    (metric : MetricCuts G d) (hn : M.mem n M.omega)
    (A : M.Map α n G.carrier) (Z : M.Map ζ n G.carrier)
    (P : WordScan G α n p) (S : WordScan G ζ n q)
    (BT : BudgetTape M cost n Q totals)
    (rows : ∀ i, M.mem i n → SameFactorCut M G d (M.app α i) (M.app ζ i) (M.app cost i)) :
    ∀ j, M.mem j (M.succ n) → RawAccumulatedCut M d M.empty M.one M.omega j
      (M.app p j) (M.app q j) (M.app totals j) := by
  let Pair j := M.mem j (M.succ n) → ∀ x y c, M.atPair p j x → M.atPair q j y → M.atPair totals j c →
    RawAccumulatedCut M d M.empty M.one M.omega j x y c
  let env := push (M.succ n) (push p (push q (push totals (push d (push M.empty (push M.one (M.env M.omega)))))))
  have all : ∀ j, M.mem j M.omega → Pair j := by
    refine M.induct env (fun e => M.mem (e 0) (e 1) → ∀ x y c, M.atPair (e 2) (e 0) x →
      M.atPair (e 3) (e 0) y → M.atPair (e 4) (e 0) c →
      RawAccumulatedCut M (e 5) (e 6) (e 7) (e 8) (e 0) x y c)
      ((D.atom M 0 1).imp (D.every (D.every (D.every
        ((D.atPair M 5 3 2).imp ((D.atPair M 6 3 1).imp ((D.atPair M 7 3 0).imp
          (dRawAccumulatedCut M 8 9 10 11 3 2 1 0)))))))) ?_ ?_
    · change Pair M.empty
      intro _ x y c xp yq ct
      exact .inl ⟨rfl,((map_at P.map xp).symm.trans P.start).trans
        (((map_at S.map yq).symm.trans S.start).symm), (map_at BT.graph ct).symm.trans BT.initial⟩
    · intro i _ ih
      change Pair i at ih
      change Pair (M.succ i)
      intro jt x y c xp yq ct
      have il := insertion_predecessor_row hn jt
      have it := (M.mem_succ _ _).mpr (.inl il)
      have last := ih it _ _ _ (P.map.2 _ it).2 (S.map.2 _ it).2 (BT.graph.2 _ it).2
      have numbers := BT.next i il
      obtain ⟨r,costEq,_,_,row⟩ := rows i il
      have αG := (A.2 _ il).1
      have ζG := (Z.2 _ il).1
      have pG := (P.map.2 _ it).1
      have qG := (S.map.2 _ it).1
      rw [← map_at P.map xp,← map_at S.map yq,← map_at BT.graph ct,P.step _ il,S.step _ il]
      refine .inr ⟨M.succ_ne i,?_⟩
      rcases numbers.2.2 with ⟨zero,copy⟩|⟨a,b,u,v,w,t,oldEq,rowEq,newEq,rad,add⟩
      · have same : M.app p i = M.app q i := by
          rcases last with ⟨_,same,_⟩|⟨_,a,b,eq,h,_⟩
          · exact same
          · exact (positive_budget_not_zero h (eq.symm.trans zero)).elim
        have pairCut := (metric.left _ (M.app α i) (M.app ζ i) pG αG ζG r).mp row
        exact ⟨r.num,r.den,copy.trans costEq,radius_valid r,
          (cut_test_iff r _ _ _).mpr (same ▸ (show r.small d (G.prod (M.app p i) (M.app α i))
            (G.prod (M.app p i) (M.app ζ i)) from pairCut))⟩
      · have oldCut : CutTest M d (M.app p i) (M.app q i) a b := by
          rcases last with ⟨_,_,zero⟩|⟨_,a',b',eq,_,hit⟩
          · exact (positive_budget_not_zero rad (oldEq.symm.trans zero)).elim
          · obtain ⟨e1,e2⟩ := ordered_inj (eq.symm.trans oldEq)
            exact e1 ▸ e2 ▸ hit
        obtain ⟨e1,e2⟩ := ordered_inj (costEq.symm.trans rowEq)
        have totalRad : IsRadius M M.omega M.empty w t := by
          obtain ⟨a',b',eq,h⟩ := numbers.2.1
          obtain ⟨e1,e2⟩ := ordered_inj (eq.symm.trans newEq)
          exact e1 ▸ e2 ▸ h
        let prior := actual_radius rad
        let total := actual_radius totalRad
        have sum : prior.sum r total := (add_iff prior r total).mp (e1.symm ▸ e2.symm ▸ add)
        have hit := metric_product_cut metric pG qG αG ζG prior r total sum
          ((cut_test_iff prior _ _ _).mp oldCut) row
        exact ⟨w,t,newEq,totalRad,(cut_test_iff total _ _ _).mpr hit⟩
  intro j jt
  exact all j (M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ jt) jt _ _ _
    (P.map.2 _ jt).2 (S.map.2 _ jt).2 (BT.graph.2 _ jt).2

theorem factor_product_terminal_cut {G : GroupCode M}
    {d n α ζ p q cost Q totals : M.obj}
    (metric : MetricCuts G d) (hn : M.mem n M.omega)
    (A : M.Map α n G.carrier) (Z : M.Map ζ n G.carrier)
    (P : WordScan G α n p) (S : WordScan G ζ n q)
    (BT : BudgetTape M cost n Q totals)
    (rows : ∀ i, M.mem i n → SameFactorCut M G d (M.app α i) (M.app ζ i) (M.app cost i))
    (bound : Radius M) (terminal : Terminal M M.omega M.empty M.one n totals bound.num bound.den) :
    bound.small d (M.app p n) (M.app q n) := by
  have nt : M.mem n (M.succ n) := (M.mem_succ _ _).mpr (.inr rfl)
  have close := factor_cut_prefix_budget metric hn A Z P S BT rows _ nt
  rcases close with ⟨_,same,_⟩|⟨nz,a,b,code,rad,cut⟩
  · exact same ▸ metric.diag _ (P.map.2 _ nt).1 bound
  · rcases terminal with ⟨empty,_⟩|⟨_,u,v,c,rc,read,_,cmp⟩
    · exact (nz empty).elim
    · obtain ⟨e1,e2⟩ := ordered_inj (code.symm.trans ((map_at BT.graph read).trans rc))
      have cmp' : Compare M a b bound.num bound.den := by rw [e1,e2]; exact cmp
      let r := actual_radius rad
      exact metric.upper _ _ (P.map.2 _ nt).1 (S.map.2 _ nt).1 r bound
        ((compare_iff r bound).mp cmp') ((cut_test_iff r _ _ _).mp cut)

end IU16410.DouchaMixed
