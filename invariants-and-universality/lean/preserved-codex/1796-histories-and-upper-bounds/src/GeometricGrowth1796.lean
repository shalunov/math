import PositiveMomentStage1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R T U p f P x d : M.obj} {a b c r s t : Radius M}

/-- The supremum of a bounded geometric progression would move strictly
    upward under multiplication, while still bounding every term. -/
theorem Tables.unbounded (m : Tables M Q T U) (h : Strict (unitRadius M) t) (a : Radius M) :
    ∃ n b, M.mem n M.omega ∧ raised M U t n = frac b ∧ ¬b.le a := by
  apply Classical.byContradiction
  intro bad
  let V := M.app U (frac t)
  obtain ⟨L,q⟩ := M.cut Q (push M.omega (M.env V))
    (fun s => ∀ i y, M.mem i (s 1) → M.atPair (s 2) i y → Ground.Below M y (s 0))
    (by repeat first | apply dBelow | apply D.atom | apply D.atPair | apply D.imp | apply D.every)
  change ∀ z, M.mem z L ↔ M.mem z Q ∧
    ∀ i y, M.mem i M.omega → M.atPair V i y → Ground.Below M y z at q
  have read (r : Radius M) : M.mem (frac r) L ↔
      ∀ i y, M.mem i M.omega → raised M U t i = frac y → y.le r := by
    rw [q,and_iff_right (m.base.has r)]
    refine ⟨fun k _ _ hi v => below_iff.mp (k _ _ hi (m.pair hi v)),?_⟩
    intro k i y hi v
    obtain ⟨b,rfl⟩ := (m.base _).mp (pair_domain (m.pow.row m.base t) v).2
    exact below_iff.mpr (k i b hi (map_at (m.pow.row m.base t) v))
  have ha := (read a).mpr (fun i y hi v => Classical.byContradiction (fun no => bad ⟨i,y,hi,v,no⟩))
  obtain ⟨u,v,e⟩ := round_bounds m.base (L := L) (fun _ h' => ((q _).mp h').1) ⟨a,ha⟩
  have ne : u ≠ Q := by
    intro eq
    obtain ⟨r,k,l⟩ := (e _).mp (show M.mem (frac (unitRadius M)) u from eq.symm ▸ m.base.has _)
    exact k.2 ((read _).mp l _ _ M.laws.infinity.1.1 (m.zero t))
  obtain ⟨b,c,w,k,no,o,r⟩ := scaled_window m.base v ne h
  obtain ⟨z,i,j⟩ := (e _).mp r
  refine no ((e _).mpr ⟨b,k,(read _).mpr ?_⟩)
  intro n y hn g
  obtain ⟨y',g'⟩ := m.value t (M.laws.infinity.1.2 _ hn)
  exact (m.pow.step m.base hn g g').le_of_mul o
    (le_radius ((read _).mp j _ _ (M.laws.infinity.1.2 _ hn) g') i.1)

theorem Exponent.grid (e : Exponent M Q R T U p f P) (hd : M.mem d M.omega)
    (nd : d ≠ M.empty) :
    ∃ l u : Radius M, l.den = d ∧ u.den = d ∧ u.num = M.succ l.num ∧
      ¬M.mem (frac l) p ∧ M.mem (frac u) p := by
  have cut := (e.line _).mp e.cut
  obtain ⟨b,hb⟩ := cut.finite
  obtain ⟨n,hn,g,k⟩ := frac_den_ge b hd nd
  obtain ⟨C,c⟩ := M.cut M.omega (push d (push p (M.env M.empty)))
    (fun s => s 0 ≠ s 3 ∧ M.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change ∀ i, M.mem i C ↔ M.mem i M.omega ∧ i ≠ M.empty ∧ M.atPair p i d at c
  have hC := (c n).mpr ⟨hn,g,cut.upper _ _ k hb⟩
  obtain ⟨i,hi,j0⟩ := M.laws.foundation _ (nonempty_set hC)
  obtain ⟨o,v,r⟩ := (c _).mp hi
  obtain ⟨j,hj,rfl⟩ := (M.pred i o).resolve_left v
  let u : Radius M := ⟨M.succ j,d,o,hd,v,nd⟩
  have nz : j ≠ M.empty := by
    intro eq
    have l : u.le (unitRadius M) := by
      obtain ⟨A,h⟩ := M.cartesian u.num M.one
      obtain ⟨B,y⟩ := M.cartesian M.one d
      have id : u.num = M.one := congrArg M.succ eq
      rw [id] at h
      have one := ZFCModel.trans (into_right y nd) (small_of_equinum (singleton_product_cardinal y))
      exact ⟨A,B,by rw [id]; exact h,y,ZFCModel.trans (small_of_equinum (singleton_product_cardinal h))
        (ZFCModel.trans one (sym_bound (singleton_product_cardinal y)))⟩
    obtain ⟨b',h',no⟩ := e.gt
    exact no (cut.upper u b' (le_radius l (le_radius (unit_le_two _) h'.1)) r)
  exact ⟨⟨j,d,hj,hd,nz,nd⟩,u,rfl,rfl,rfl,
    fun v' => j0 _ ((M.mem_succ _ _).mpr (.inr rfl)) ((c _).mpr ⟨hj,nz,v'⟩),r⟩

end IU1796.History
