import TaggedBlocks1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {a b c s t u : Radius M} {A B C D P H L J N : M.obj}

theorem expand_tags (x : Tagged M A B C) (e : M.Equinum C D)
    (y : M.Product D P H) (m : M.Product A P L) (n : M.Product B P J)
    (k : Tagged M L J N) : M.Equinum H N := by
  obtain ⟨_,p⟩ := M.cartesian C P
  exact equinum_transitive (product_equinum y p (card_back e) (same_card _ _))
    (tagged_product_distribution x m n p k)

theorem expanded_side (p : M.Product A B C)
    (k : M.Product B P L) (m : M.Product C P J) (n : M.Product A H N)
    (d : M.Equinum L H) : M.Equinum J N := by
  obtain ⟨_,r⟩ := M.cartesian A L
  exact equinum_transitive (product_associate p k m r) (product_equinum r n (same_card M A) d)

theorem radius_switch (r : a.sum b s) (v : a.sum c t) (g : s.sum c u) :
    t.sum b u := by
  obtain ⟨I,J,L,K,i,j,l,k,m,n⟩ := r
  obtain ⟨I',J',L',K',i',j',l',k',m',n'⟩ := v
  obtain ⟨X,Y,Z,D,x,y,z,d,e,f⟩ := g
  obtain ⟨X',x'⟩ := M.cartesian t.num b.den
  obtain ⟨Y',y'⟩ := M.cartesian b.num t.den
  obtain ⟨Z',_,z'⟩ := finite_tagged_sum (finite_radius_product t.numNat b.denNat x')
    (finite_radius_product b.numNat t.denNat y')
  obtain ⟨D',d'⟩ := M.cartesian t.den b.den
  obtain ⟨A,h⟩ := M.cartesian I c.den
  obtain ⟨B,p⟩ := M.cartesian J c.den
  obtain ⟨A',h'⟩ := M.cartesian I' b.den
  obtain ⟨B',p'⟩ := M.cartesian J' b.den
  obtain ⟨T,_,w⟩ := finite_tagged_sum
    (block_finite (finite_radius_product a.numNat b.denNat i) (finite_nat c.denNat) h)
    (block_finite (finite_radius_product b.numNat a.denNat j) (finite_nat c.denNat) p)
  obtain ⟨S,_,q⟩ := finite_tagged_sum
    (block_finite (finite_radius_product a.numNat c.denNat i') (finite_nat b.denNat) h')
    (block_finite (finite_radius_product c.numNat a.denNat j') (finite_nat b.denNat) p')
  obtain ⟨F,_,r1⟩ := finite_tagged_sum
    (block_finite (finite_radius_product a.numNat c.denNat i') (finite_nat b.denNat) h')
    (finite_radius_product c.numNat s.denNat y)
  obtain ⟨E,_,r2⟩ := finite_tagged_sum
    (block_finite (finite_radius_product a.numNat c.denNat i') (finite_nat b.denNat) h')
    (finite_radius_product b.numNat t.denNat y')
  have ce := expanded_side j k' p y' n'
  have be := expanded_side j' k p' y n
  have u1 := equinum_transitive (expand_tags l m x h p w)
    (tagged_equinum w r2 (product_exchange_middle i i' h h') ce)
  have u2 := equinum_transitive (expand_tags l' m' x' h' p' q)
    (tagged_equinum q r1 (same_card _ _) be)
  have f1 := finite_radius_product c.numNat s.denNat y
  have f2 := finite_radius_product b.numNat t.denNat y'
  obtain ⟨_,o1⟩ := M.cartesian K c.den
  obtain ⟨_,o2⟩ := M.cartesian K' b.den
  have den := equinum_transitive (product_equinum d' o2 (card_back n') (same_card _ _))
    (equinum_transitive (product_exchange_middle k' k o2 o1)
      (product_equinum o1 d n (same_card _ _)))
  refine ⟨X',Y',Z',D',x',y',z',d',?_,equinum_transitive den f⟩
  have fin (H J : M.obj) (eq : M.Equinum H J) (f' : FiniteSet M H) : FiniteSet M J := by
    obtain ⟨o,z0,b0⟩ := f'
    exact ⟨o,z0,equinum_transitive (card_back eq) b0⟩
  obtain ⟨_,_,a1⟩ := finite_tagged_sum
    (fin _ _ u2 (finite_radius_product t.numNat b.denNat x')) f2
  obtain ⟨_,_,a2⟩ := finite_tagged_sum
    (fin _ _ u1 (finite_radius_product s.numNat c.denNat x)) f1
  exact equinum_transitive (tagged_equinum z' a1 u2 (same_card _ _))
    (equinum_transitive (antisymm (tag_move r1 a1 r2 a2) (tag_move r2 a2 r1 a1))
      (equinum_transitive (tagged_equinum a2 z (card_back u1) (same_card _ _)) e))

end IU1796.History
