import CutReciprocal1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f g w x y z : M.obj} {a b c : Radius M}

theorem unit_increment (s : (unitRadius M).sum a b) : Strict (unitRadius M) b := by
  refine ⟨sum_lower s,fun l => ?_⟩
  obtain ⟨A,B,N,D,p,q,r,d,e,m⟩ := s
  obtain ⟨x,hx⟩ := product_point q a.numPos (unitRadius M).denPos
  let y := M.ordered M.one x
  have hy : M.mem y N := (r _).mpr (.inr ⟨_,hx,rfl⟩)
  obtain ⟨C,k⟩ := M.cut N (M.env y) (fun u => u 0 ≠ u 1) (by sets16410)
  obtain ⟨_,t⟩ := M.relate A C (M.env M.empty) (fun u => u 1 = M.ordered (u 2) (u 0)) (by sets16410)
  change M.Rel A C _ (fun u v => v = M.ordered M.empty u) at t
  have ac : M.AtMost A C := by
    refine disjoint_codes t (fun u hu => ⟨_,(k _).mpr ⟨(r _).mpr (.inl ⟨u,hu,rfl⟩),?_⟩,rfl⟩)
      (fun _ _ _ _ _ _ h j => (ordered_inj (h.symm.trans j)).2)
    exact fun v => M.succ_ne _ (ordered_inj v).1.symm
  have gap := strict_card_from_omission (show FiniteSet M N from ⟨_,b.numNat,e⟩)
    (fun _ h => ((k _).mp h).1) hy (fun h => ((k _).mp h).2 rfl) ac
  have eq : D = A := M.laws.ext _ _ (fun i => (d i).trans (p i).symm)
  subst D
  exact gap.2 (ZFCModel.trans (small_of_equinum e) (ZFCModel.trans (unit_numer (reverse_le l))
    (sym_bound m)))

theorem Coefficients.unit_gap (m : Coefficients M Q R f g w) (hx : M.mem x R) (nx : x ≠ Q) :
    joinVal M f w x ≠ w := by
  obtain ⟨a,no⟩ := ((m.line _).mp hx).excludes m.add.1 nx
  obtain ⟨b,p⟩ := radius_sum_exists (unitRadius M) a
  intro eq
  have h := (m.test b).mpr (unit_increment p)
  rw [← eq] at h
  obtain ⟨v,t,u,h1,h2,k,l⟩ := (m.add.2.2 _ _ m.one hx b).mp h
  obtain ⟨t',g,d⟩ := ((m.line _).mp hx).round _ h2
  have lt := g.left ((radius_le_total a t').resolve_right
    (fun o => no (((m.line _).mp hx).upper _ _ o d)))
  exact l.2 (((m.test _).mp h1).sum lt p k).1

theorem RealOp.add_gap (m : RealOp M Q R f Radius.sum) (l : CutLine M Q R)
    (hx : M.mem x R) (hy : M.mem y R) (no : ¬M.sub x y) :
    ∃ z, M.mem z R ∧ z ≠ Q ∧ M.sub y (joinVal M f x z) := by
  have pt : ∃ r : Radius M, M.mem (frac r) x ∧ ¬M.mem (frac r) y := by
    apply Classical.byContradiction
    intro bad
    apply no
    intro i h
    obtain ⟨r,rfl⟩ := (m.1 _).mp (((l _).mp hx).sub _ h)
    exact Classical.byContradiction (fun n => bad ⟨r,h,n⟩)
  obtain ⟨r,h,n⟩ := pt
  obtain ⟨v,g,u⟩ := ((l _).mp hx).round _ h
  obtain ⟨j,b,k,le⟩ := radius_positive_slack r v g.1 g.2
  obtain ⟨s,i⟩ := smaller_radius j
  obtain ⟨z,t,p⟩ := principal m.1 s
  have ez := (l _).mpr t
  have a' := m.sum_at l hx ez u ((p _).mpr i) k
  refine ⟨z,ez,fun e => ((p _).mp (e.symm ▸ m.1.has s)).2 (radius_self _),?_⟩
  intro w' hw
  obtain ⟨o,rfl⟩ := (m.1 _).mp (((l _).mp hy).sub _ hw)
  exact ((l _).mp (m.closed hx ez)).upper _ _
    (le_radius le ((radius_le_total r o).resolve_right
      (fun q => n (((l _).mp hy).upper _ _ q hw)))) a'

end IU1796.History
