import RealGraphs1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q T U f : M.obj} {a b c : Radius M}

def unitRadius (M : ZFCModel.{0}) : Radius M :=
  ⟨M.one,M.one,(twoRadius M).denNat,(twoRadius M).denNat,M.succ_ne _,M.succ_ne _⟩

def Repeated (M : ZFCModel.{0}) (o w t a f : M.obj) :=
  M.atPair f o w ∧ ∀ i j v z, j = M.succ i → M.atPair f i v → M.atPair f j z →
    ∃ d, d = M.ordered a v ∧ M.atPair t d z

def RowPowers (M : ZFCModel.{0}) (Q T U : M.obj) :=
  FracOp M T Times ∧ (∃ V, (∀ f, M.mem f V ↔ M.Map f M.omega Q) ∧ M.Map U Q V) ∧
    ∀ a, M.mem a Q → Repeated M M.empty (frac (unitRadius M)) T a (M.app U a)

/-- Each row computes successive positive fraction powers at all
    ordinals in the model's own omega. -/
theorem powers (q : Fractions M Q) : ∃ T U, RowPowers M Q T U := by
  obtain ⟨T,t⟩ := (frac_ops q).2
  obtain ⟨V,v⟩ := M.map_space M.omega Q
  obtain ⟨H,h⟩ := M.relate Q V (push M.empty (push (frac (unitRadius M)) (M.env T)))
    (fun s => Repeated M (s 2) (s 3) (s 4) (s 0) (s 1)) (by unfold Repeated; sets16410)
  change M.Rel Q V H (Repeated M M.empty (frac (unitRadius M)) T) at h
  have row : ∀ u, M.mem u Q → ∃ f, M.mem f V ∧ Repeated M M.empty (frac (unitRadius M)) T u f := by
    intro u hu
    obtain ⟨r,rfl⟩ := (q _).mp hu
    obtain ⟨L,l⟩ := M.relate Q Q (push (frac r) (M.env T))
      (fun s => ∃ d, d = M.ordered (s 2) (s 0) ∧ M.atPair (s 3) d (s 1)) (by sets16410)
    change M.Rel Q Q L (fun x y => ∃ d, d = M.ordered (frac r) x ∧ M.atPair T d y) at l
    obtain ⟨g,m,p⟩ := ZFCModel.select l (fun x hx => by
      obtain ⟨b,rfl⟩ := (q _).mp hx
      obtain ⟨c,k⟩ := times_exists r b
      exact ⟨_,q.has c,_,rfl,(t _ _ _).mpr k⟩)
    obtain ⟨f,k,e⟩ := M.iterate m (q.has (unitRadius M))
    refine ⟨f,(v _).mpr k,e.1,?_⟩
    rintro i _ x y rfl a b
    have hi := (pair_domain k a).1
    rw [← map_at k a,← map_at k b,M.run_eval m k e i hi]
    exact p _ (k.2 _ hi).1
  obtain ⟨U,m,d⟩ := ZFCModel.select h row
  exact ⟨T,U,t,⟨V,v,m⟩,d⟩

def raised (M : ZFCModel.{0}) (U : M.obj) (a : Radius M) (n : M.obj) :=
  M.app (M.app U (frac a)) n

theorem RowPowers.row (p : RowPowers M Q T U) (q : Fractions M Q) (a : Radius M) :
    M.Map (M.app U (frac a)) M.omega Q := by
  obtain ⟨V,v,m⟩ := p.2.1
  exact (v _).mp (m.2 _ (q.has a)).1

theorem RowPowers.step (p : RowPowers M Q T U) (q : Fractions M Q) {n : M.obj}
    (hn : M.mem n M.omega) (u : raised M U a n = frac b)
    (v : raised M U a (M.succ n) = frac c) : Times a b c := by
  have m := p.row q a
  obtain ⟨d,rfl,k⟩ := (p.2.2 _ (q.has a)).2 _ _ _ _ rfl
    (m.2 n hn).2 (m.2 _ (M.laws.infinity.1.2 _ hn)).2
  unfold raised at u v
  rw [u,v] at k
  exact (p.1 _ _ _).mp k

end IU1796.History
