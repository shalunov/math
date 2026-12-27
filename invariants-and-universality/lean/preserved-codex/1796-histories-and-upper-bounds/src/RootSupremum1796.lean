import ClarksonAssembly1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R T U p f P x y B : M.obj} {a b c r : Radius M}

theorem unit_le_two (M : ZFCModel.{0}) : (unitRadius M).le (twoRadius M) :=
  le_numerator (M := M) (i := M.one) (j := M.two) (D := M.one)
    (fun _ k => (M.mem_succ _ _).mpr (.inl k)) (unitRadius M).numNat (twoRadius M).numNat
    (unitRadius M).denNat (M.succ_ne _) (M.succ_ne _) (M.succ_ne _)

theorem Exponent.unit_bound (e : Exponent M Q R T U p f P) (h : M.mem (frac b) p) :
    (unitRadius M).le b := by
  obtain ⟨z,l,k⟩ := e.gt
  exact le_radius (le_radius (unit_le_two M) l.1) ((radius_le_total _ _).resolve_right
    (fun z' => k (((e.line _).mp e.cut).upper _ _ z' h)))

theorem Exponent.over_one (e : Exponent M Q R T U p f P) (hx : M.mem x R)
    (le : (unitRadius M).le r) (h : M.mem (frac r) (M.app P x)) : M.mem (frac r) x := by
  obtain ⟨w,k,u,v,z,h',o,_,l,_⟩ := (e.upper _ hx _).mp h
  have t : Tables M Q T U := ⟨e.fractions,e.rows⟩
  apply ((e.line _).mp hx).upper _ _ _ h'
  rcases radius_le_total u (unitRadius M) with m|m
  · exact le_radius m le
  obtain ⟨a,b,p',q,n⟩ := (t.root_compare (e.unit_bound o)).1 m l
  have h1 := same_radius (p'.symm.trans (t.first u))
  have h2 := same_radius (q.symm.trans (t.first w))
  subst a b
  exact le_radius n.1 k.1

def RootSegment (M : ZFCModel.{0}) (R P y B : M.obj) :=
  ∀ x, M.mem x B ↔ M.mem x R ∧ M.sub y (M.app P x)

theorem Exponent.segment (e : Exponent M Q R T U p f P) (hy : M.mem y R) :
    ∃ B x, RootSegment M R P y B ∧ CutSup M Q B x := by
  obtain ⟨A,m⟩ := M.cut R (push P (M.env y))
    (fun s => ∃ z, M.atPair (s 1) (s 0) z ∧ M.sub (s 2) z) (by sets16410)
  have j : RootSegment M R P y A := by
    refine fun u => (m _).trans (and_congr_right (fun hu => ⟨?_,?_⟩))
    · rintro ⟨z,h,g⟩
      change M.atPair P u z at h
      rw [map_at e.map h]
      exact g
    · exact fun h => ⟨_,(e.map.2 _ hu).2,h⟩
  obtain ⟨a,h⟩ := ((e.line _).mp hy).finite
  obtain ⟨b,_,l,k⟩ := joint_bound a (unitRadius M)
  obtain ⟨v,g,d⟩ := principal e.fractions b
  obtain ⟨x,s⟩ := cut_sup e.fractions g (A := A)
    (fun u hu => (e.line _).mp ((j _).mp hu).1) (fun u hu z hz => by
      obtain ⟨i,rfl⟩ := (e.fractions _).mp (g.sub _ hz)
      obtain ⟨p',q⟩ := (j _).mp hu
      have w := ((d _).mp hz).1
      exact e.over_one p' (le_radius k.1 w) (q _ (((e.line _).mp hy).upper _ _ (le_radius l.1 w) h)))
  exact ⟨A,x,j,s⟩

end IU1796.History
