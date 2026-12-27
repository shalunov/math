import IndexedTests1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

/-- Each small power set has size strictly below the fixed K. -/
theorem small_powers (M : ZFCModel.{0}) (gch : M.GCH) :
    ∀ a, M.mem a M.K → ∃ b, M.mem b M.K ∧ M.AtMost (M.power a) b := by
  obtain ⟨u,m,inf,_,cof⟩ := M.aleph_cofinal _ _
    ⟨M.laws.omegaOne_spec.1,.inr M.laws.omegaOne_spec.2.1⟩ M.laws.K_spec
  intro a ha
  obtain ⟨i,hi,ai⟩ := cof _ ha
  obtain ⟨j,hj,ij⟩ := cof _ (m.2 _ hi).1
  obtain ⟨b,next,eq⟩ := gch _ (inf _ hi)
  have lt : M.mem b M.K := by
    rcases next.2.2 _ (inf _ hj).1 ij with e|v
    · exact e.symm ▸ (m.2 _ hj).1
    · exact M.laws.K_spec.1.1.1.1 _ (m.2 _ hj).1 _ v
  exact ⟨b,lt,ZFCModel.trans (power_mono (sub_bound ((inf _ hi).1.1.1 _ ai)))
    (small_of_equinum eq)⟩

/-- Internal dense subgroup, original and restricted gauges, and literal
    tables for the actual ordinal enumeration. -/
def DenseData (t k Q : M.obj) :=
  ∃ D : GroupCode M, ∃ s ι e d b U P R,
    DenseGuest G t k D s ι e ∧ LeftGauge G t d ∧ LeftGauge D s d ∧
    LeftBasis G t b ∧ Tables D k Q d e b U P R ∧
    (∀ W, Satisfies G W → Satisfies D W) ∧ (Abelian G → Abelian D)

theorem dense_data (hk : M.InfiniteCard k) (a : Metrizable G t) (w : WeightLE G t k)
    (Q : M.obj) : DenseData G t k Q := by
  obtain ⟨D,s,ι,e,h⟩ := dense_guest G hk a w
  obtain ⟨d,g⟩ := metrize G a
  obtain ⟨b,B⟩ := left_basis G a
  obtain ⟨U,P,R,r⟩ := tables D (Q := Q) h.enumeration B.map d
  refine ⟨D,s,ι,e,d,b,U,P,R,h,g,restricted_gauge G g h.restriction h.trace,B,r,
    fun _ => dense_words G h,?_⟩
  intro ab x y hx hy
  rw [h.restriction.prod _ _ hx hy,h.restriction.prod _ _ hy hx]
  exact ab _ _ (h.hull.subset _ hx) (h.hull.subset _ hy)

def Realized (t k Q Z T C B : M.obj) :=
  ∃ H : GroupCode M, ∃ s f d, Guest H k Q d s ∧ Copy G H f ∧ TopEmbedding G H t s f ∧
    M.mem (diagram H d) Z ∧ M.app T (diagram H d) = s ∧
    Chart H Q d s (M.app C (diagram H d)) ∧
    (M.mem (diagram H d) B ↔ Abelian G) ∧
    ∀ W V, WordSystem M W → LawRoster M Z W V →
      (M.mem (diagram H d) V ↔ Satisfies G W)

theorem realize {Q Z T C B : M.obj} (cp : M.CountablePower k) (q : Fractions M Q)
    (r : Roster M k Q Z T) (c : Together M k Q Z T C) (ab : AbelianRoster M Z B)
    (a : Metrizable G t) (w : WeightLE G t k) : Realized G t k Q Z T C B := by
  obtain ⟨_,g⟩ := metrize G a
  obtain ⟨H,s,f,sub,j,ma,mw,emb⟩ := small_copy G (point_bound G cp w g) a w
  obtain ⟨_,u⟩ := metrize H ma
  obtain ⟨d,clean,b,_⟩ := trim H q u
  have guest : Guest H k Q d s := ⟨sub,ma,mw,clean,b⟩
  have hz := ((r.2 _ _).mp ⟨H,d,rfl,guest⟩).1
  obtain ⟨_,_,l⟩ := c
  obtain ⟨chart,eq⟩ := l H d s guest
  refine ⟨H,s,f,d,guest,j,emb,hz,eq,chart,?_,?_⟩
  · exact (ab.2 H d).trans ⟨fun h => (copy_abelian G j).mpr h.2,
      fun h => ⟨hz,(copy_abelian G j).mp h⟩⟩
  · intro W V _ law
    exact (law.2 H d).trans ⟨fun h => (copy_words G j).mpr h.2,
      fun h => ⟨hz,(copy_words G j).mp h⟩⟩

/-- This is the input to the positive host construction. Z is an
    internal set of diagrams. Neither Z nor its cardinal bound is a host. -/
theorem positive_group_diagrams (M : ZFCModel.{0}) (gch : M.GCH) :
    M.Next M.omega M.omegaOne ∧ M.IsAleph M.omegaOne M.K ∧
    M.CountablePower M.K ∧
    (∀ a, M.mem a M.K → ∃ b, M.mem b M.K ∧ M.AtMost (M.power a) b) ∧
    ∃ κ Q E Z T C B, M.Next M.K κ ∧ M.Equinum (M.power M.K) κ ∧
      Fractions M Q ∧ M.AtMost Q M.omega ∧ M.Map E M.omega Q ∧ M.Onto E M.omega Q ∧
      M.AtMost Z κ ∧ Roster M M.K Q Z T ∧ Together M M.K Q Z T C ∧
      AbelianRoster M Z B ∧ (∀ W, WordSystem M W → ∃ V, LawRoster M Z W V) ∧
      ∀ (G : GroupCode M) t, Metrizable G t → WeightLE G t M.K →
        M.AtMost G.carrier M.K ∧ DenseData G t M.K Q ∧ Realized G t M.K Q Z T C B := by
  have cp := M.ground_sequences gch
  have hk := M.laws.K_spec.1
  obtain ⟨κ,next,eq⟩ := gch _ hk
  obtain ⟨Q,q,count⟩ := fractions M
  obtain ⟨E,m,o⟩ := enumerate (q.has (twoRadius M)) count
  obtain ⟨Z,T,size,r⟩ := roster hk next eq q count
  obtain ⟨C,c⟩ := simultaneous q r
  obtain ⟨B,ab⟩ := abelian_roster M Z
  exact ⟨M.laws.omegaOne_spec,M.laws.K_spec,cp,small_powers M gch,κ,Q,E,Z,T,C,B,
    next,eq,q,count,m,o,size,r,c,ab,fun W _ => law_roster M Z W,fun G _ a w =>
      ⟨ground_size G gch a w,dense_data G hk a w Q,realize G cp q r c ab a w⟩⟩

end IU1796.Ground
