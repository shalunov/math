import RootSupremum1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R T U p f P x y B : M.obj} {a b c r : Radius M}

theorem CutSup.approx (s : CutSup M Q B x) (q : Fractions M Q)
    (l : Strict a b) (n : ¬M.mem (frac b) x)
    (v : ∀ z, M.mem z B → UpperCut M Q z) :
    ∃ z, M.mem z B ∧ ¬M.mem (frac a) z := by
  apply Classical.byContradiction
  intro no
  obtain ⟨d,k,j⟩ := principal q a
  refine n (s.2.2 d k ?_ _ ((j _).mpr l))
  intro z hz u hu
  obtain ⟨w,rfl⟩ := (q _).mp (k.sub _ hu)
  exact (v _ hz).upper _ _ ((j _).mp hu).1
    (Classical.byContradiction (fun bad => no ⟨z,hz,bad⟩))

theorem Exponent.root_upper (e : Exponent M Q R T U p f P) (hy : M.mem y R)
    (d : RootSegment M R P y B) (s : CutSup M Q B x) : M.sub (M.app P x) y := by
  have hx := (e.line _).mpr s.1
  intro t ht
  obtain ⟨i,rfl⟩ := (e.fractions _).mp (((e.line _).mp (e.map.2 _ hx).1).sub _ ht)
  apply Classical.byContradiction
  intro no
  obtain ⟨w,m,b,u,v,k,h,j,o,r'⟩ := (e.upper _ hx _).mp ht
  obtain ⟨a,l,g⟩ := s.1.round _ k
  obtain ⟨z,a',z'⟩ := principal e.fractions a
  have hz := (e.line _).mpr a'
  have sub : M.sub y (M.app P z) := by
    intro n hn
    obtain ⟨t,rfl⟩ := (e.fractions _).mp (((e.line _).mp hy).sub _ hn)
    have le := (radius_le_total i t).resolve_right (fun v' =>
      no (((e.line _).mp hy).upper _ _ v' hn))
    exact (e.upper _ hz _).mpr ⟨_,m.right le,b,u,v,(z' _).mpr l,h,j,o,r'⟩
  exact ((z' _).mp (s.2.1 z ((d _).mpr ⟨hz,sub⟩) _ g)).2 (radius_self _)

theorem Exponent.root_lower (e : Exponent M Q R T U p f P) (hy : M.mem y R)
    (d : RootSegment M R P y B) (s : CutSup M Q B x) : M.sub y (M.app P x) := by
  have hx := (e.line _).mpr s.1
  intro u hu
  obtain ⟨j,rfl⟩ := (e.fractions _).mp (((e.line _).mp hy).sub _ hu)
  by_cases z : x = Q
  · rw [z,e.zero]
    exact e.fractions.has j
  obtain ⟨i,l,h⟩ := ((e.line _).mp hy).round _ hu
  apply Classical.byContradiction
  intro bad
  refine e.no_gap ⟨i,j,l,?_⟩
  intro t ht
  obtain ⟨a,b,c,lt,no,r,k⟩ := scaled_window e.fractions s.1 z ht
  obtain ⟨v,hv,n⟩ := s.approx e.fractions lt no (fun w hw => (e.line _).mp ((d _).mp hw).1)
  obtain ⟨mv,p'⟩ := (d _).mp hv
  obtain ⟨w,o,A,C,D,ma,mc,md,r1,r2⟩ := (e.upper _ mv _).mp (p' _ h)
  have low := (radius_le_total a A).resolve_right
    (fun l' => n (((e.line _).mp mv).upper _ _ l' ma))
  obtain ⟨V,y'⟩ := times_exists t A
  have up := s.1.upper _ _ (r.monotone y' (radius_self _) low) k
  refine ⟨A,C,D,w,V,mc,md,r1,r2,o,y',?_⟩
  rintro ⟨B',D',w',q,m,t1,t2,h'⟩
  exact bad ((e.upper _ hx _).mpr ⟨w',h',V,B',D',up,q,m,t1,t2⟩)

theorem Exponent.onto (e : Exponent M Q R T U p f P) : M.Onto P R R := by
  intro y hy
  obtain ⟨B,x,d,s⟩ := e.segment hy
  exact ⟨x,(e.line _).mpr s.1,M.laws.ext _ _
    (fun z => ⟨e.root_upper hy d s z,e.root_lower hy d s z⟩)⟩

end IU1796.History
