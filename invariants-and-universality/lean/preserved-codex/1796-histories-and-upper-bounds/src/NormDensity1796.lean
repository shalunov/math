import ExponentReadout1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {Q R d f k' : M.obj}

/-- Internal metric density. All positive radii of M occur here. -/
def DensityLE (d k : M.obj) :=
  ∃ A, M.sub A G.carrier ∧ M.AtMost A k ∧
    ∀ x, M.mem x G.carrier → ∀ r : Radius M,
      ∃ a, M.mem a A ∧ M.mem (frac r) (M.app d (difference G x a))

theorem density_of_size (h : CutNorm G Q R f d) (c : M.AtMost G.carrier k') :
    DensityLE G d k' := by
  refine ⟨_,fun _ i => i,c,?_⟩
  intro x hx r
  refine ⟨x,hx,?_⟩
  unfold difference
  rw [(show G.prod (G.inverse x) x = G.id from (G.inv_law _ hx).1),h.zero]
  exact h.add.1.has r

theorem definite_delta (a : Definite G Q d) {x y : M.obj}
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier)
    (e : M.app d (difference G x y) = Q) : x = y := by
  have l := a _ (delta_mem G hx hy) e
  have k := congrArg (G.prod x) l
  unfold difference at k
  rw [← assoc G hx (inverse_mem G hx) hy,
    (show G.prod x (G.inverse x) = G.id from (G.inv_law _ hx).2),
    (show G.prod G.id y = y from (G.unit_law _ hy).1),
    (show G.prod x G.id = x from (G.unit_law _ hx).2)] at k
  exact k.symm

theorem density_size (cp : M.CountablePower k') (h : CutNorm G Q R f d)
    (de : Definite G Q d) (ab : Abelian G) (w : DensityLE G d k') :
    M.AtMost G.carrier k' := by
  obtain ⟨A,sub,sz,root⟩ := w
  obtain ⟨b,t⟩ := cut_distance G h
  have gauge := t.pre G h ab
  obtain ⟨P,p,onto⟩ := enumerate_radii h.add.1
  obtain ⟨V,v⟩ := M.map_space M.omega A
  obtain ⟨L,l⟩ := M.relate G.carrier V (push P (M.env b))
    (fun u => ∀ i r a, M.atPair (u 2) i r → M.atPair (u 1) i a →
      Test M (u 3) (u 0) a r) (by unfold Test; sets16410)
  change M.Rel G.carrier V L (fun x y => ∀ i r a, M.atPair P i r → M.atPair y i a →
    Test M b x a r) at l
  refine ZFCModel.trans (disjoint_codes l ?_ ?_) (sequence_mono cp sz (fun _ hv => (v _).mp hv))
  · intro x hx
    obtain ⟨T,m⟩ := M.relate M.omega A (push P (push b (M.env x)))
      (fun s => ∀ r, M.atPair (s 2) (s 0) r → Test M (s 3) (s 4) (s 1) r)
      (by unfold Test; sets16410)
    change M.Rel M.omega A T (fun i a => ∀ r, M.atPair P i r → Test M b x a r) at m
    obtain ⟨y,g,e⟩ := ZFCModel.select m (fun i hi => by
      obtain ⟨r,u⟩ := (h.add.1 _).mp (p.2 _ hi).1
      obtain ⟨a,j,k⟩ := root _ hx r
      refine ⟨a,j,fun _ t' => ?_⟩
      rw [← map_at p t',← u]
      exact test_iff.mpr ((t _ _ hx (sub _ j) r).mpr k))
    refine ⟨y,(v _).mpr g,?_⟩
    intro i r a hi ha
    rw [← map_at g ha]
    exact e _ (pair_domain p hi).1 _ hi
  · intro x y z hx hy hz i j
    apply definite_delta G de hx hy
    apply (t.near G h hx hy).mp
    intro r
    obtain ⟨a,c,s,k⟩ := two_steps r
    obtain ⟨n,hn,e⟩ := onto _ (h.add.1.has a)
    obtain ⟨hu,hv⟩ := ((v _).mp hz).2 _ hn
    have ha := sub _ hu
    have m : M.atPair P n (frac a) := e ▸ (p.2 _ hn).2
    exact gauge.upper _ _ hx hy _ _ k
      (gauge.triangle _ _ _ hx ha hy _ _ _ s (test_iff.mp (i _ _ _ m hv))
        (gauge.symm _ _ hy ha _ (test_iff.mp (j _ _ _ m hv))))

end IU1796.History
