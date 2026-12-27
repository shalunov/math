import ScanRestrictions1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R Z f n j b x F : M.obj}

def Contributions (M : ZFCModel.{0}) (Z Q R f b x F : M.obj) :=
  M.Map F (M.power Z) R ∧ M.app F M.empty = Q ∧
  (∀ A i, M.sub A Z → M.mem i Z → ¬M.mem i A →
    M.app F (M.adjoin A i) = joinVal M f (M.app F A) (M.app b i)) ∧
  ∃ S, M.sub S Z ∧ FiniteSet M S ∧ ∀ A, M.sub A Z → M.sub S A → M.app F A = x

theorem adjoin_sub {A i : M.obj} (h : M.sub A Z) (u : M.mem i Z) :
    M.sub (M.adjoin A i) Z := fun _ v =>
  ((M.adjoin_iff _ _ _).mp v).elim (h _) (fun e => e.symm ▸ u)

theorem FiniteMoment.contributions (k : FiniteMoment M Q R f Z b x)
    (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R) :
    ∃ F, Contributions M Z Q R f b x F := by
  obtain ⟨l,_,n,j,u,hn,⟨⟨m,h⟩,hits⟩,p,y⟩ := k
  obtain ⟨F,mf,out⟩ := subtotals a c hn m l
  have zero := (c _).mpr (zero_cut a.1)
  refine ⟨F,mf,?_,?_,?_⟩
  · obtain ⟨d,t,s,q,e⟩ := out M.empty (fun _ g => (M.laws.empty_spec _ g).elim)
    obtain ⟨_,w⟩ := M.relate M.omega R (M.env Q) (fun g => g 1 = g 2) (by sets16410)
    obtain ⟨v,g,r⟩ := ZFCModel.select w (fun _ _ => ⟨Q,zero,rfl⟩)
    change ∀ i, M.mem i M.omega → M.app v i = Q at r
    have init : Accumulates M M.empty M.omega Q R f n j d v := by
      refine ⟨g,r _ M.laws.infinity.1.1 ▸ (g.2 _ M.laws.infinity.1.1).2,?_⟩
      intro i z α β o ρ _ _ _ val prev nxt
      have o' := (map_at g prev).symm.trans (r _ (pair_domain g prev).1)
      have ρ' := (map_at g nxt).symm.trans (r _ (pair_domain g nxt).1)
      have β' := (map_at s.1 val).symm.trans
        (s.outside (pair_domain s.1 val).1 (M.laws.empty_spec _))
      rw [o',ρ',β']
      exact (a.read zero zero).mpr (a.add_zero c zero)
    exact (map_at q.1 e).symm.trans
      ((scan_same a c hn m h s.1 s.1 init q (fun _ _ => rfl)).trans (r _ hn))
  · intro A i sub hi fresh
    obtain ⟨d,t,s,q,e⟩ := out A sub
    obtain ⟨d',t',s',q',e'⟩ := out _ (adjoin_sub sub hi)
    have hv := (l.2 _ hi).1
    have k := scan_increment (z := i) a c hn m h s.1 s'.1 hv q q' (fun r hr => by
      have w := (m.2 _ hr).1
      by_cases hit : M.app j r = i
      · rw [ite_eq_left hit,hit,s.outside hi fresh,a.add_zero_left c hv,
          s'.inside l hi ((M.adjoin_iff _ _ _).mpr (.inr rfl))]
      rw [ite_eq_right hit]
      by_cases inA : M.mem (M.app j r) A
      · rw [s.inside l w inA,s'.inside l w ((M.adjoin_iff _ _ _).mpr (.inl inA))]
      rw [s.outside w inA,s'.outside w (fun g => ((M.adjoin_iff _ _ _).mp g).elim inA hit)])
    rw [← map_at q.1 e,← map_at q'.1 e']
    by_cases seen : Seen M j n i
    · exact k.1 seen
    have b0 := map_at l (Classical.byContradiction (fun n' => seen ((hits i hi).mp n')))
    rw [k.2 seen,b0,a.add_zero c (q.1.2 _ hn).1]
  obtain ⟨S,sub,fin,r⟩ := image_finite m (finite_nat hn)
  refine ⟨S,sub,fin,fun A s cover => ?_⟩
  obtain ⟨d,t,v,q,e⟩ := out A s
  rw [← map_at p.1 y,← map_at q.1 e]
  exact scan_same a c hn m h l v.1 p q (fun _ hi => v.inside l (m.2 _ hi).1 (cover _ (r _ hi)))

end IU1796.History
