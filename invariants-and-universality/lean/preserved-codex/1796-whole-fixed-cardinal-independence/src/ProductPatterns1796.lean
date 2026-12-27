import ReadDigits1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {G H : GroupCode M} {s t f T U W V X P n : M.obj}

/-- Actual, internally indexed finite products of points. The outer
    neighbourhood is fixed independently of the inner neighbourhood. -/
def Pattern (G : GroupCode M) (s T U : M.obj) :=
  ∃ W, M.mem W s ∧ M.mem G.id W ∧ ∀ V, M.mem V s → M.mem G.id V →
    ∃ n P X, M.mem n M.omega ∧ M.mem M.empty n ∧ M.Product M.K M.omega P ∧
      M.Map X P G.carrier ∧
      ∀ r b, M.atPair (M.app T n) r b → ∀ k, M.mem k M.omega →
        ∃ l z, M.Map l n G.carrier ∧ WordValue G l n z ∧
          (∀ i, M.mem i n → M.app l i = joinVal M X (M.app r i) k) ∧
          (M.mem k (M.app U b) → M.mem z V) ∧ (M.mem z W → M.mem k (M.app U b))

def RankFamily (M : ZFCModel.{0}) (T : M.obj) :=
  ∀ n, M.mem n M.omega →
    M.atPair T n (M.app T n) ∧ Ranked M M.K M.omegaOne n (M.app T n) ∧
    ∀ e, M.atPair T n e → M.app T n = e

theorem Pattern.lift (h : Pattern G s T U) (ranks : RankFamily M T)
    (e : TopEmbedding G H s t f) : Pattern H t T U := by
  obtain ⟨W,w,i,p⟩ := h
  obtain ⟨A,a,y,q⟩ := e.2.2 _ w _ G.unit_mem i
  rw [e.1.1.2.1] at y
  refine ⟨A,a,y,?_⟩
  intro V hv v
  obtain ⟨B,b,u,k⟩ := e.2.1 _ hv _ G.unit_mem (by rw [e.1.1.2.1]; exact v)
  obtain ⟨n,P,X,hn,hn',j,m,decode⟩ := p _ b u
  obtain ⟨Y,g,d⟩ := precompose m e.1.1.1
  refine ⟨_,_,_,hn,hn',j,g,?_⟩
  intro r c rc l hl
  have mr := ((ranks _ hn).2.1.row rc).1.1
  obtain ⟨z,x,mz,ev,eu,ea,eb⟩ := decode _ _ rc _ hl
  obtain ⟨s',ms,ss,ey⟩ := word_map e.1.1 hn mz ev
  refine ⟨_,_,ms,ey,?_,fun o => k _ (ea o),fun o => eb (q _ (word_mem ev) o)⟩
  intro i hi
  rw [(along mz e.1.1.1 ms).mp ss i hi,eu _ hi]
  exact (d _ (prod_hit j (mr.2 _ hi).1 hl)).symm

def MissesPatterns (M : ZFCModel.{0}) (Z : M.obj) :=
  ∃ T U, RankFamily M T ∧ M.Map U M.omegaOne (M.power M.omega) ∧
    ∀ (G : GroupCode M) s, Pattern G s T U → ¬ ReceivesOne Z G s

end IU1796.Lower
