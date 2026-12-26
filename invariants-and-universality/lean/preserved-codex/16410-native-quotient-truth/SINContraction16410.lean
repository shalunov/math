import SINPivotSplit16410

/-! Exact Birkhoff--Kakutani dyadic contraction in the given (possibly
nonstandard) ZFC model. A least counterexample is chosen inside its
actual omega by its Separation and Foundation. No external finite
word induction or assumed real metric is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9800000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

private def BadLength (M : ZFCModel.{0}) (O ω A mul e basis powers len : M.obj) : Prop :=
  ∃ i d U x num den, M.mem i ω ∧ M.atPair powers i d ∧ M.atPair basis i U ∧
    ¬M.mem x U ∧ M.mem den ω ∧ den ≠ O ∧ (∃ a, M.mem a ω ∧ M.Equinum num a) ∧
    LengthWord M O ω A mul e basis powers len x num den ∧ BelowScale M num den d

private theorem dBadLength (M : ZFCModel.{0}) (O ω A mul e basis powers len : Nat) :
    M.D (fun s => BadLength M (s O) (s ω) (s A) (s mul) (s e) (s basis) (s powers) (s len)) := by
  unfold BadLength
  repeat first | apply dLengthWord | apply dBelowScale | apply D.equi | apply D.atom |
    apply D.atPair | apply D.neg | apply D.equal | apply D.both | apply D.some

/-- Below one dyadic radius, the true whole word product is in the
matching ordinary neighborhood of identity. -/
theorem length_word_contraction (G : GroupCode M) {t basis powers : M.obj}
    (B : NormalCubeBasis G t basis) (D : DyadicDenominators M powers) :
    ∀ {len i x num den : M.obj}, M.mem len M.omega → M.mem i M.omega →
      M.mem den M.omega → den ≠ M.empty → FiniteSet M num →
      LengthWord M M.empty M.omega G.carrier G.mul G.id basis powers len x num den →
      BelowScale M num den (M.app powers i) → M.mem x (M.app basis i) := by
  classical
  let bad len := BadLength M M.empty M.omega G.carrier G.mul G.id basis powers len
  let pars := push M.empty (push M.omega (push G.carrier (push G.mul (push G.id (push basis (M.env powers))))))
  obtain ⟨C,hC⟩ := M.cut M.omega pars
    (fun s => BadLength M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0))
    (dBadLength M 1 2 3 4 5 6 7 0)
  have char (len) : M.mem len C ↔ M.mem len M.omega ∧ bad len := hC len
  have closed : C = M.empty := by
    apply Classical.byContradiction
    intro nz
    obtain ⟨len,lc,min⟩ := M.laws.foundation C nz
    obtain ⟨ln,lenBad⟩ := (char len).mp lc
    obtain ⟨i,d,U,x,num,den,hi,idp,iU,no,denNat,denPos,fin,word,tot⟩ := lenBad
    have ei : M.app powers i = d := map_at D.map idp
    have eU : M.app basis i = U := map_at B.map iU
    subst d U
    obtain ⟨l,lv,alloc,lm,lvm,raw,edges,A⟩ := word
    have val := (raw_word_value G ln lm).mp raw
    have lenPos : len ≠ M.empty := by
      intro e
      subst len
      obtain ⟨u,up,ux⟩ := val
      have eq : x = G.id := (map_at up.map ux).symm.trans up.start
      exact no (eq.symm ▸ B.identity i hi)
    have sn := M.laws.infinity.1.2 i hi
    have fDen : FiniteSet M den := ⟨den,denNat,antisymm (M.refl_bound _) (M.refl_bound _)⟩
    obtain ⟨j,L,R,hj,pre,post,halfL,halfR⟩ := balanced_allocation_pivot ln lenPos fin fDen denPos
      (D.map.2 _ sn).1 (D.next i hi) A tot
    obtain ⟨k,a,b,hk,prod,wordL,wordR⟩ := split_weighted_pivot G ln hj lm lvm val edges A pre post
    have step {k x cmd : M.obj} (kl : M.mem k len) (fN : FiniteSet M cmd)
        (w : LengthWord M M.empty M.omega G.carrier G.mul G.id basis powers k x cmd den)
        (cost : BelowScale M cmd den (M.app powers (M.succ i))) :
        M.mem x (M.app basis (M.succ i)) := by
      apply Classical.byContradiction
      intro notMem
      exact min k kl ((char k).mpr ⟨M.omega_ord.1 _ ln _ kl,
        M.succ i,_,_,x,cmd,den,sn,(D.map.2 _ sn).2,(B.map.2 _ sn).2,notMem,
        denNat,denPos,fN,w,cost⟩)
    have left := step hj (finite_sub (fun z hz => ((pre z).mp hz).1) fin) wordL halfL
    have right := step hk (finite_sub (fun z hz => ((post z).mp hz).1) fin) wordR halfR
    have center : M.mem (M.app l j) (M.app basis (M.succ i)) := by
      have levω := (lvm.2 j hj).1
      exact allocated_factor_half_level G B D hi levω hj (lvm.2 j hj).2 A tot
        (edges j _ _ _ hj (lm.2 j hj).2 (lvm.2 j hj).2 (B.map.2 _ levω).2)
    exact no (prod.symm ▸ (B.next i hi).2 _ _ _ left center right)
  intro len i x num den hl hi hden nz fn w below
  apply Classical.byContradiction
  intro fail
  have h := (char len).mpr ⟨hl,i,_,_,x,num,den,hi,(D.map.2 _ hi).2,(B.map.2 _ hi).2,fail,
    hden,nz,fn,w,below⟩
  exact M.laws.empty_spec _ (closed ▸ h)

/-- Reverse inclusion of the actual dyadic cut in its exact original
basis set, with weight level zero and all nonstandard levels included. -/
theorem word_cut_dyadic_contract (G : GroupCode M) {t basis powers i x : M.obj}
    (B : NormalCubeBasis G t basis) (D : DyadicDenominators M powers) (hi : M.mem i M.omega)
    (cut : WordCut M M.empty M.omega G.carrier G.mul G.id basis powers x
      (dyadicRadius D i hi).num (dyadicRadius D i hi).den) :
    M.mem x (M.app basis i) := by
  obtain ⟨num,den,nω,dω,dpos,word,cost⟩ := cut
  obtain ⟨len,l,lv,alloc,ln,lm,lvm,value,edges,A⟩ := word
  exact length_word_contraction G B D ln hi dω dpos
    ⟨num,nω,antisymm (M.refl_bound num) (M.refl_bound num)⟩
    ⟨l,lv,alloc,lm,lvm,value,edges,A⟩ (cost_lt_below_scale.mp cost)

end IU16410.SINMetric

#print axioms IU16410.SINMetric.length_word_contraction
#print axioms IU16410.SINMetric.word_cut_dyadic_contract
