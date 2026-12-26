import UnionBound16410
import InternalMetric

/-! Same-model size estimate for the roster of labeled metric-group
diagrams below the fixed singular cardinal. The roster is an actual
internal product of powersets, not an external collection of structures. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000

namespace IU16410.DouchaRoster
open ZFCModel
variable {M : ZFCModel.{0}}

private theorem omega_atMost {k : M.obj} (hk : M.InfiniteCard k) : M.AtMost M.omega k := by
  rcases hk.2 with e|e
  · exact e.symm ▸ M.refl_bound M.omega
  · exact sub_bound (hk.1.1.1 _ e)

private theorem pow_next_below_fixed {k : M.obj} (gch : M.GCH)
    (hk : M.InfiniteCard k) (kK : M.mem k M.K) :
    ∃ d, M.InfiniteCard d ∧ M.mem d M.K ∧ M.Equinum (M.power k) d ∧ M.AtMost k d := by
  obtain ⟨d,next,pow⟩ := gch k hk
  obtain ⟨f,fm,increasing,spec⟩ := M.laws.K_spec.2
  obtain ⟨i,hi,eq⟩ := (spec k).mp ⟨kK,hk⟩
  have o1 : M.InfiniteCard M.omegaOne :=
    ⟨M.laws.omegaOne_spec.1,.inr M.laws.omegaOne_spec.2.1⟩
  obtain ⟨j,hj,ij⟩ := larger o1 hi
  have field := (spec (M.app f j)).mpr ⟨j,hj,rfl⟩
  have greater : M.mem k (M.app f j) := eq ▸ (increasing i j hi hj).mp ij
  have dK : M.mem d M.K := by
    rcases next.2.2 _ field.2.1 greater with e|e
    · exact e.symm ▸ field.1
    · exact M.laws.K_spec.1.1.1.1 _ field.1 _ e
  have kSub := next.1.1.1 _ next.2.1
  have dw : M.mem M.omega d := hk.2.elim (fun e => e ▸ next.2.1) (fun e => kSub _ e)
  have dinf : M.InfiniteCard d := ⟨next.1,.inr dw⟩
  exact ⟨d,dinf,dK,pow,sub_bound kSub⟩

private theorem prod_cap {a b c k : M.obj} (hk : M.InfiniteCard k)
    (p : M.Product a b c) (ak : M.AtMost a k) (bk : M.AtMost b k) : M.AtMost c k := by
  obtain ⟨P,hP⟩ := M.cartesian k k
  exact ZFCModel.trans (product_bound p hP ak bk) (square hk hP)

def Diagram (M : ZFCModel.{0}) (A mul unit inv cut : M.obj) : M.obj :=
  M.ordered A (M.ordered mul (M.ordered unit (M.ordered inv cut)))

/-- Count all labeled group diagrams on subsets of the given smaller
infinite cardinal. The normalized distance relation records exactly
the original positive-rational comparisons on the original group. -/
theorem metric_diagram_roster (gch : M.GCH) {k : M.obj}
    (hk : M.InfiniteCard k) (small : M.mem k M.K) :
    ∃ R c, M.mem c M.K ∧ M.AtMost R c ∧
      ∀ (G : GroupCode M) (_t d : M.obj), M.sub G.carrier k →
        ∃ cut, M.mem (Diagram M G.carrier G.mul G.id G.inv cut) R ∧
          ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∀ q : Radius M,
            (q.small d x y ↔ q.small cut x y) := by
  obtain ⟨c,ic,cK,pe,kc⟩ := pow_next_below_fixed gch hk small
  obtain ⟨P,hP⟩ := M.cartesian k k
  obtain ⟨T,hT⟩ := M.cartesian P k
  obtain ⟨Q,hQ⟩ := M.cartesian M.omega M.omega
  obtain ⟨D,hD⟩ := M.cartesian P Q
  let A := M.power k
  let B := M.power T
  let C := M.power P
  let V := M.power D
  obtain ⟨R0,r0⟩ := M.cartesian C V
  obtain ⟨R1,r1⟩ := M.cartesian k R0
  obtain ⟨R2,r2⟩ := M.cartesian B R1
  obtain ⟨R,rR⟩ := M.cartesian A R2
  have pk := square hk hP
  have tk := prod_cap hk hT pk (M.refl_bound k)
  have qk := prod_cap hk hQ (omega_atMost hk) (omega_atMost hk)
  have dk := prod_cap hk hD pk qk
  have A' : M.AtMost A c := small_of_equinum pe
  have B' : M.AtMost B c := ZFCModel.trans (power_mono tk) A'
  have C' : M.AtMost C c := ZFCModel.trans (power_mono pk) A'
  have V' : M.AtMost V c := ZFCModel.trans (power_mono dk) A'
  refine ⟨R,c,cK,prod_cap ic rR A' (prod_cap ic r2 B' (prod_cap ic r1 kc (prod_cap ic r0 C' V'))),?_⟩
  intro G _t d gs
  obtain ⟨cut,hCut⟩ := M.cut D (M.env d) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  change ∀ z, M.mem z cut ↔ M.mem z D ∧ M.mem z d at hCut
  have gid := gs _ G.unit_mem
  have invS : M.sub G.inv P := by
    intro z hz
    obtain ⟨x,hx,e⟩ := G.unary.1 _ hz
    exact (hP _).mpr ⟨x,_,gs _ hx,gs _ (G.unary.2 _ hx).1,e⟩
  have mulS : M.sub G.mul T := by
    intro z hz
    obtain ⟨xy,p,mp⟩ := G.binary
    obtain ⟨a,ha,e⟩ := mp.1 _ hz
    obtain ⟨x,y,hx,hy,e'⟩ := (p a).mp ha
    exact (hT _).mpr ⟨a,_,(hP _).mpr ⟨x,y,gs _ hx,gs _ hy,e'⟩,gs _ (mp.2 _ ha).1,e⟩
  refine ⟨cut,(rR _).mpr ⟨_,_,(M.laws.power_spec _ _).mpr gs,
    (r2 _).mpr ⟨_,_,(M.laws.power_spec _ _).mpr mulS,
      (r1 _).mpr ⟨_,_,gid,(r0 _).mpr ⟨_,_,(M.laws.power_spec _ _).mpr invS,
        (M.laws.power_spec _ _).mpr (fun z hz => ((hCut z).mp hz).1),rfl⟩,rfl⟩,rfl⟩,rfl⟩,?_⟩
  intro x y hx hy q
  have p := (hP _).mpr ⟨x,y,gs _ hx,gs _ hy,rfl⟩
  have r := (hQ _).mpr ⟨q.num,q.den,q.numNat,q.denNat,rfl⟩
  have rr := (hD (M.ordered (M.ordered x y) (M.ordered q.num q.den))).mpr ⟨_,_,p,r,rfl⟩
  exact ⟨fun h => (hCut _).mpr ⟨rr,h⟩,fun h => ((hCut _).mp h).2⟩

end IU16410.DouchaRoster

#print axioms IU16410.DouchaRoster.metric_diagram_roster
