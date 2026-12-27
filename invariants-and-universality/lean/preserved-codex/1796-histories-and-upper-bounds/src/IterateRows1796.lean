import CountLayers1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q T U n m : M.obj} {a b c d : Radius M}

theorem Times.unique (h : Times a b c) (k : Times a b d) : c = d := by
  obtain ⟨A,B,p,q,v,w⟩ := h
  obtain ⟨C,D,r,s,x,y⟩ := k
  have l := nat_count_eq c.numNat d.numNat (equinum_transitive (card_back v)
    (equinum_transitive (product_equinum p r (same_card M _) (same_card M _)) x))
  have t := nat_count_eq c.denNat d.denNat (equinum_transitive (card_back w)
    (equinum_transitive (product_equinum q s (same_card M _) (same_card M _)) y))
  cases c
  cases d
  dsimp only at l t
  subst_vars
  rfl

theorem Tables.tower (e : Tables M Q T U) (hn : M.mem n M.omega)
    (hm : M.mem m M.omega) (h : raised M U a n = frac b) :
    ∃ i P, M.mem i M.omega ∧ M.Product n m P ∧ M.Equinum P i ∧
      raised M U a i = raised M U b m := by
  let A := M.app U (frac a)
  let B := M.app U (frac b)
  obtain ⟨f,s⟩ := nat_offset_exists hn
  have bare : M.Product n M.empty M.empty := by
    intro x
    exact ⟨fun v => (M.laws.empty_spec _ v).elim,fun ⟨_,_,_,v,_⟩ => (M.laws.empty_spec _ v).elim⟩
  have aux : ∀ k, M.mem k M.omega → ∃ i P x, M.mem i M.omega ∧ M.Product n k P ∧
      M.Equinum P i ∧ M.atPair A i x ∧ M.atPair B k x := by
    refine M.induct (push M.omega (push n (push A (M.env B))))
      (fun r => ∃ i P x, M.mem i (r 1) ∧ M.Product (r 2) (r 0) P ∧ M.Equinum P i ∧
        M.atPair (r 3) i x ∧ M.atPair (r 4) (r 0) x)
      (by repeat first | apply D.product | apply D.equi | apply D.atom | apply D.atPair |
            apply D.both | apply D.some)
      ⟨_,_,_,M.laws.infinity.1.1,bare,same_card M _,e.pair M.laws.infinity.1.1 (e.zero a),
        e.pair M.laws.infinity.1.1 (e.zero b)⟩ ?_
    rintro k hk ⟨i,P,x,hi,t,j,r,w⟩
    change M.mem i M.omega at hi
    obtain ⟨c',rfl⟩ := (e.base _).mp (pair_domain (e.pow.row e.base a) r).2
    obtain ⟨W,p⟩ := M.cartesian n (M.succ k)
    have hf := (s.map.2 _ hi).1
    have sk := M.laws.infinity.1.2 _ hk
    obtain ⟨y,ry⟩ := e.value a hf
    obtain ⟨z,rz⟩ := e.value b sk
    have g := e.shift s hi h (x := c') (map_at (e.pow.row e.base a) r) ry
    have l := e.pow.step e.base hk (a := b) (b := c') (map_at (e.pow.row e.base b) w) rz
    have eq := g.unique l
    subst z
    exact ⟨_,_,_,hf,p,layer_step t p j hi s,e.pair hf ry,e.pair sk rz⟩
  obtain ⟨i,P,x,hi,t,j,r,w⟩ := aux m hm
  exact ⟨i,P,hi,t,j,(map_at (e.pow.row e.base a) r).trans
    (map_at (e.pow.row e.base b) w).symm⟩

end IU1796.History
