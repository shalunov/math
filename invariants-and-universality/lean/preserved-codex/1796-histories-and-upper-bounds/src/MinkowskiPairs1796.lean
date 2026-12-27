import TotalAddition1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f g T U p P B : M.obj}

def RootBound (M : ZFCModel.{0}) (f B x y z : M.obj) :=
  M.sub (joinVal M f (M.app B x) (M.app B y)) (M.app B z)

theorem root_bound_code (a : RealOp M Q R f Radius.sum) (m : M.Map B R R) :
    Four M R (fun x y z _ => RootBound M f B x y z) := by
  obtain ⟨V,w⟩ := M.cartesian R R
  obtain ⟨H,r⟩ := M.relate V V (push B (M.env f))
    (fun s => ∃ x y z t i j k l, s 0 = M.ordered x y ∧ s 1 = M.ordered z t ∧
      M.atPair (s 2) x i ∧ M.atPair (s 2) y j ∧ M.atPair (s 2) z k ∧
      Mult M (s 3) i j l ∧ M.sub l k) (by unfold Mult; sets16410)
  change M.Rel V V H (fun α β => ∃ x y z t i j k l, α = M.ordered x y ∧ β = M.ordered z t ∧
    M.atPair B x i ∧ M.atPair B y j ∧ M.atPair B z k ∧ Mult M f i j l ∧ M.sub l k) at r
  refine ⟨H,fun x y z t hx hy hz ht => (r.2 _ _ (prod_hit w hx hy) (prod_hit w hz ht)).trans ?_⟩
  have o {u} := a.read (u := u) (m.2 _ hx).1 (m.2 _ hy).1
  constructor
  · rintro ⟨_,_,_,_,i,j,k,l,v,u,b,c,d,q,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj v
    obtain ⟨rfl,rfl⟩ := ordered_inj u
    obtain rfl := map_at m b
    obtain rfl := map_at m c
    obtain rfl := map_at m d
    rw [← o.mp q] at h
    exact h
  exact fun h => ⟨_,_,_,_,_,_,_,_,rfl,rfl,(m.2 _ hx).2,(m.2 _ hy).2,(m.2 _ hz).2,o.mpr rfl,h⟩

def PairLength (M : ZFCModel.{0}) (f B P x y : M.obj) :=
  M.app B (pSum M f P x y)

def PairTriangle (M : ZFCModel.{0}) (R f B P : M.obj) :=
  ∀ x y u v, M.mem x R → M.mem y R → M.mem u R → M.mem v R →
    M.sub (joinVal M f (PairLength M f B P x y) (PairLength M f B P u v))
      (PairLength M f B P (joinVal M f x u) (joinVal M f y v))

theorem RootGraph.zero (m : RootGraph M R P B) (e : Exponent M Q R T U p f P) :
    M.app B Q = Q := by
  have h := (m.2.1 _ ((e.line _).mpr (zero_cut e.fractions))).2
  rw [e.zero] at h
  exact h

theorem no_fails_minkowski (e : Exponent M Q R T U p f P) (m : RootGraph M R P B)
    (k : PairTriangle M R f B P) : ¬FailsMinkowski M Q R f B := by
  rintro ⟨_,_,_,_,_,_,_,a,b,c,t,bad⟩
  apply bad
  refine four_totals e.add e.line a b c c (root_bound_code e.add m.1) ?_ ?_ t
  · unfold RootBound
    rw [m.zero e,e.add.add_zero e.line ((e.line _).mpr (zero_cut e.fractions))]
    exact fun _ h => h
  intro x y z _ u v r _ hx hy hz _ hu hv hr _ h1 h2
  have l {x} (h : M.mem x R) := (m.1.2 _ h).1
  have jp := e.add.closed (l hx) (l hy)
  have kr := e.add.closed (l hu) (l hv)
  have g := k _ _ _ _ (l hx) (l hu) (l hy) (l hv)
  unfold PairLength pSum at g
  rw [(m.2.1 _ hx).1,(m.2.1 _ hu).1,(m.2.1 _ hy).1,(m.2.1 _ hv).1] at g
  have w := (e.map.2 _ jp).1
  have i := (e.map.2 _ kr).1
  have s := (m.2.2 _ _ w hz).mp (by rw [(m.2.1 _ jp).2]; exact h1)
  have d := (m.2.2 _ _ i hr).mp (by rw [(m.2.1 _ kr).2]; exact h2)
  have q := (m.2.2 _ _ (e.add.closed w i) (e.add.closed hz hr)).mpr
    (e.add.add_le e.line w i hz hr s d)
  exact fun _ h => q _ (g _ h)

end IU1796.History
