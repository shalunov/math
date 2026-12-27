import LeftBasis1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

variable {b p : M.obj}

/-- In an allocation below the i-th threshold, each symbol lies in a
    strictly later layer. This uses no conjugation or inversion. -/
theorem later {l n j i a d f u : M.obj} (D : DyadicDenominators M p)
    (A : WordAllocation M p l n a d f) (h : BelowScale M a d (M.app p i))
    (hi : M.mem i M.omega) (hj : M.mem j n) (hu : M.mem u M.omega)
    (e : M.atPair l j u) : M.mem i u := by
  obtain ⟨T,t,_,lt⟩ := h
  obtain ⟨C,Q,c,q,eq⟩ := A.2.2 _ _ _ hj e (D.map.2 u hu).2
  have small : M.AtMost C a := sub_bound (fun x hx => ((c _).mp hx).1)
  have impossible (le : M.AtMost (M.app p u) (M.app p i)) : False :=
    lt (ZFCModel.trans (sym_bound eq) (product_atMost q t small le))
  rcases M.omega_ord.2.2 _ _ hi hu with rfl|ok|lt
  · exact (impossible (M.refl_bound _)).elim
  · exact ok
  · exact (impossible (sub_bound (M.omega_ord.2.1 _ (D.map.2 _ hi).1 _
      (dyadic_order_forward D _ _ hi lt)))).elim

/-- Closure at a fixed length. The middle factor is read from the word.
    The two side factors use strictly shorter allocations. -/
def Contracts (M : ZFCModel.{0}) (z ω X m e b p n : M.obj) : Prop :=
  ∀ i U c a d x, M.mem i ω → M.atPair b i U → M.atPair p i c →
    M.mem d ω → d ≠ z → (∃ k, M.mem k ω ∧ M.Equinum a k) →
    LengthWord M z ω X m e b p n x a d → BelowScale M a d c → M.mem x U

theorem lengths (B : LeftBasis G t b) (D : DyadicDenominators M p) :
    ∀ n, M.mem n M.omega →
      Contracts M M.empty M.omega G.carrier G.mul G.id b p n := by
  let ok := Contracts M M.empty M.omega G.carrier G.mul G.id b p
  have step (n) (hn : M.mem n M.omega) (ih : ∀ k, M.mem k n → ok k) : ok n := by
    intro i U c a d x hi iu ic hd nz fin w cost
    rw [← map_at B.map iu]
    rw [← map_at D.map ic] at cost
    obtain ⟨l,v,f,ml,mv,value,edges,A⟩ := w
    have val := (raw_word_value G hn ml).mp value
    by_cases zero : n = M.empty
    · subst n
      obtain ⟨u,run,e⟩ := val
      rw [← map_at run.map e,run.start]
      exact B.unit i hi
    have hs := M.laws.infinity.1.2 i hi
    have fd : FiniteSet M d := ⟨_,hd,antisymm (M.refl_bound _) (M.refl_bound _)⟩
    obtain ⟨j,L,R,hj,pre,post,lc,rc⟩ := balanced_allocation_pivot hn zero fin fd nz
      (D.map.2 _ hs).1 (D.next i hi) A cost
    obtain ⟨k,y,z,hk,expr,yl,zr⟩ := split_weighted_pivot G hn hj ml mv val edges A pre post
    have part {r s w} (hr : M.mem r n) (sub : M.sub s a)
        (word : LengthWord M M.empty M.omega G.carrier G.mul G.id b p r w s d)
        (bound : BelowScale M s d (M.app p (M.succ i))) :
        M.mem w (M.app b (M.succ i)) :=
      ih r hr _ _ _ _ _ _ hs (B.map.2 _ hs).2 (D.map.2 _ hs).2 hd nz
        (finite_sub sub fin) word bound
    obtain ⟨hv,jv⟩ := mv.2 j hj
    rw [expr]
    exact (B.step _ hi).2 _ _ _
      (part hj (fun w hw => ((pre w).mp hw).1) yl lc)
      (after_level G B hv (later D A cost hi hj hv jv) _
        (edges j _ _ _ hj (ml.2 _ hj).2 jv (B.map.2 _ hv).2))
      (part hk (fun w hw => ((post w).mp hw).1) zr rc)
  let env := push M.empty (push M.omega (push G.carrier
    (push G.mul (push G.id (push b (M.env p))))))
  obtain ⟨bad,read⟩ := M.cut M.omega env
    (fun s => ¬Contracts M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0)) (by
      unfold Contracts
      repeat first | apply dLengthWord | apply dBelowScale | apply ZFCModel.D.equi | apply ZFCModel.D.atom |
        apply ZFCModel.D.atPair | apply ZFCModel.D.neg | apply ZFCModel.D.equal | apply ZFCModel.D.both | apply ZFCModel.D.some |
        apply ZFCModel.D.every | apply ZFCModel.D.imp)
  change ∀ n, M.mem n bad ↔ M.mem n M.omega ∧ ¬ok n at read
  intro n hn
  apply Classical.byContradiction
  intro fail
  obtain ⟨r,hr,minimal⟩ := M.laws.foundation bad
    (nonempty_set ((read n).mpr ⟨hn,fail⟩))
  obtain ⟨rω,no⟩ := (read r).mp hr
  exact no (step r rω (fun k h => Classical.byContradiction fun missing =>
    minimal k h ((read k).mpr ⟨M.omega_ord.1 _ rω _ h,missing⟩)))

theorem contracts_cut (B : LeftBasis G t b) (D : DyadicDenominators M p)
    {i x : M.obj} (hi : M.mem i M.omega)
    (h : WordCut M M.empty M.omega G.carrier G.mul G.id b p x
      (dyadicRadius D i hi).num (dyadicRadius D i hi).den) :
    M.mem x (M.app b i) := by
  obtain ⟨a,d,ha,hd,nz,⟨n,l,v,f,hn,w⟩,cost⟩ := h
  exact lengths G B D n hn i _ _ _ _ x hi (B.map.2 _ hi).2 (D.map.2 _ hi).2 hd nz
    ⟨a,ha,antisymm (M.refl_bound _) (M.refl_bound _)⟩
    ⟨l,v,f,w⟩ (cost_lt_below_scale.mp cost)

end IU1796.Ground
