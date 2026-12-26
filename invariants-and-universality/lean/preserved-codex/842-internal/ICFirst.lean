import ICFirstTable
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l n m f g p q u v t s U B A T C D : V}

namespace ZF
variable (h : ZF z w)
include h
theorem firstFlow (rules : Rules z w C m g U B p q) (win : firstWins z w U B A T)
    (tb : firstTable z w U B T t g p q D) (nt : N w t) (tz : t ≠ z) :
    flow h C m D := by
  refine ⟨h.firstCoherent rules tb,?_⟩
  intro n a b c nn _ wt
  obtain ⟨x,y,node,pend⟩ := (tb _ _ _ _ nn).mp wt
  obtain ⟨px,py,ma,_,ok,fl⟩ := id node
  obtain ⟨i,j,pd,rat',nz,sf⟩ := h.positiveCharge rules nn px py ok ma
  obtain ⟨ib,jc⟩ := h.pendingUnique rules.ig px py pd pend
  subst i; subst j
  let r := Q.ofRat h rat'
  refine ⟨r,rfl,rfl,(Q.positive r).mpr ((h.zeroLe rat'.1).resolve_right nz),sf,?_⟩
  intro k d e' nk sides
  obtain ⟨u,v,l,s,_,_,_,_,prices'⟩ := h.priceExists rules.lm ma nn nk sides
  obtain ⟨f,yf⟩ := win.1.val (x := y) ⟨n,nn,py⟩
  have nf := (win.1.typed yf).2
  have al := h.firstLegal win nn px py ok fl yf
  obtain ⟨_,_,_,_,_,i,j,o,a',_,raw,_⟩ := (rules.table _ _ _ _ nn px py nf).mp al
  let r₁ := Q.ofRat h raw.1
  let r₂ := Q.ofRat h raw.2.1
  have code : offerCode g r₁ r₂ f := raw.2.2
  have pay := (h.bidSpec rules.ig rules.lm rules.table nn px py prices'
    (r := r) pend code).mp al
  have resp := h.replySpec rules.ig rules.moves code h.zero
  have kn := h.nextMem nn nk
  refine ⟨r₁,r₂,pay.2.2,?_,?_⟩
  · by_cases iz : i = z
    · exact .inl (NN.ext iz)
    have p1 : 0 < r₁ := (Q.positive r₁).mpr ((h.zeroLe raw.1.1).resolve_right iz)
    have fz := resp.mpr (.inl ⟨rfl,p1⟩)
    obtain ⟨x',y',nd,xf,yz⟩ := h.firstExtend nn nk node al yf nf h.zero (.inl rfl)
      fz sides.2.2.1 (iff_of_false sides.2.2.2.2.1 (fun e => e rfl))
    exact .inr ((tb _ _ _ _ kn).mpr ⟨x',y',nd,
      .inr ⟨n,f,z,i,j,o,a',nk,xf,yz,raw,.inl ⟨rfl,rfl,rfl⟩⟩⟩)
  · by_cases oz : o = z
    · exact .inl (NN.ext oz)
    have p2 : 0 < r₂ := (Q.positive r₂).mpr ((h.zeroLe raw.2.1.1).resolve_right oz)
    have ft := (h.replySpec rules.ig rules.moves code nt).mpr (.inr ⟨tz,p2⟩)
    obtain ⟨x',y',nd,xf,yt⟩ := h.firstExtend nn nk node al yf nf nt (.inr rfl)
      ft sides.2.2.2.1 (iff_of_true sides.2.2.2.2.2 tz)
    exact .inr ((tb _ _ _ _ kn).mpr ⟨x',y',nd,
      .inr ⟨n,f,t,i,j,o,a',nk,xf,yt,raw,.inr ⟨tz,rfl,rfl⟩⟩⟩)

theorem firstCompact (rules : Rules z w C m g U B p q) (win : firstWins z w U B A T) :
    ∃ K r, compact w C K ∧ sub K A ∧ G m K r ∧
      ∀ u : Q h, u < Q.ofRat h rules.stake → u.below r := by
  obtain ⟨t,nt,st⟩ := h.next h.zero
  have tz := h.neZero ((st _).mpr (.inr rfl))
  obtain ⟨D,tb⟩ := h.firstTableExists rules T t
  have flow' := h.firstFlow rules win tb nt tz
  have zc := (rules.cantor z).mpr (fun _ v => (h.empty _ v).elim)
  obtain ⟨K,r,bk,ck,kr,bound⟩ :=
    h.flowCompact rules.cantor rules.lm flow' (p := Q.ofRat h rules.stake)
      (h.firstRoot tb z) zc
  exact ⟨K,r,ck,h.firstBody rules win tb nt tz bk,kr,bound⟩
end ZF
end IU842
