import IU841Shrunk
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {A a b B n : M}

theorem portionShift (h : d.Inputs K) (i : NatI h.zf)
    (ca : Coupled d (IU842.allY d.Y) A a) (cb : Coupled d (IU842.allY d.Y) B b)
    (la : IU842.law d.z d.w (IU842.allY d.Y) a)
    (p : IU842.lawPortion d.z d.w d.Y (Dn h i).val a b) : d.shrunk i.val A B := by
  intro t x y tx ty
  have my := cutMassAt h cb p.1 ty
  rw [(((zf842 h.zf).lawPortionIff la (denomPos h i)).mp p).2 t (apTyped cb.code.1 ty).1] at my
  exact divShift h i _ (cutMassAt h ca la tx) my

theorem positiveIff (h : d.Inputs K) (ca : Coupled d (IU842.allY d.Y) A a)
    (la : IU842.law d.z d.w (IU842.allY d.Y) a) :
    d.positive A ↔ IU842.mass (zf842 h.zf) a d.Y ≠ 0 := by
  constructor
  · rintro ⟨v,av,nv⟩ zero
    have mv := cutMassAt h ca la av
    rw [zero] at mv
    exact nv ((matchBack h (matchZero h).2.1).unique mv (matchZero h))
  · intro nz
    obtain ⟨v,⟨_,av⟩,_⟩ := ca.code.2 _ (subRefl d.Y)
    refine ⟨v,av,?_⟩
    rintro rfl
    exact nz (Mass.ext ((zf842 h.zf).valMass la (ca.forward h av (matchZero h))))

theorem scaleRep (h : d.Inputs K) (n A : M) (nn : d.N n) (ra : d.represented A)
    (pa : d.positive A) : ∃ B, d.represented B ∧ d.positive B ∧ d.shrunk n A B := by
  have z := zf842 h.zf
  let i : NatI h.zf := ⟨n,nn⟩
  obtain ⟨P,f,g,c⟩ := chart h
  obtain ⟨q,mq,fq,_⟩ := quotient842 h c.space
  have N := allNamed h.zf d.Y
  obtain ⟨a,ca⟩ := toCuts h N ra.1.1
  have ma := (rep842 h c mq).mpr ((ca.rep h).mp ra)
  obtain ⟨b,p,_⟩ := z.lawPortionExists ma.1 (denomPos h i)
  have mb := z.repPortion (ad842 h.zf h.ad) c.space fq ma (denomPos h i) p
  obtain ⟨B,cb⟩ := fromCuts h N mb.1.1
  refine ⟨B,(cb.rep h).mpr ((rep842 h c mq).mp mb),(positiveIff h cb mb.1).mpr ?_,
    portionShift h i ca cb ma.1 p⟩
  rw [((z.lawPortionIff ma.1 (denomPos h i)).mp p).2 _ (subRefl d.Y),ne_eq,Mass.divZeroIff]
  exact (positiveIff h ca ma.1).mp pa

theorem sumMono (h : d.Inputs K) (a b c t u : M) (p : d.plus a b c)
    (q : d.plus a t u) (bt : le b t) : le c u := by
  obtain ⟨A,fA⟩ := realize h p.1
  obtain ⟨B,fB⟩ := realize h p.2.1
  obtain ⟨C,fC⟩ := realize h p.2.2.1
  obtain ⟨T,fT⟩ := realize h q.2.1
  obtain ⟨U,fU⟩ := realize h q.2.2.1
  obtain rfl := (fitsSum h (hx := p.1) (hy := p.2.1) (hv := p.2.2.1) fA fB fC).mp p
  obtain rfl := (fitsSum h (hx := p.1) (hy := q.2.1) (hv := q.2.2.1) fA fT fU).mp q
  exact (valLe h fC fU).mpr (add_le_add le_rfl ((valLe h fB fT).mp bt))

theorem cancel (h : d.Inputs K) (x y z : M) (p : d.plus x y z) :
    (le z x ↔ y = d.O) ∧ (y = d.O → x = z) ∧ le y z := by
  have sub := plusBelow h (swapAdd h p)
  have eq : y = d.O → x = z := by
    rintro rfl
    exact plusUnique h (swapAdd h (plusZero h p.1)) p
  refine ⟨⟨?_,fun e => by rw [← eq e]; exact leRefl h p.1⟩,eq,plusBelow h p⟩
  intro t
  obtain rfl := numEq h p.1 p.2.2.1 sub t
  exact plusCancel h p (swapAdd h (plusZero h p.1))
end
end IU841.Link
