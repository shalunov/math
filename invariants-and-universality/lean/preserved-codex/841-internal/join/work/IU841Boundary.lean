import IU841Iterated

/-! Exact check of the two unbounded interface fields. The layer count in
`Data.lower` stops at the digit of one even when the section mass exceeds one.
The printed prior and the required represented sublaws stay in the unit range. -/
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {P f g m r L : M}
open IU842 (allY)


theorem doubled (h : d.Inputs K) {X A : M} (pa : d.prob X A) :
    ∃ B v, d.law (allY X) B ∧ ap B X v ∧ d.plus d.I d.I v := by
  have z := zf842 h.zf
  have N := allNamed h.zf X
  have F := z.fullField X
  obtain ⟨m,c⟩ := toCuts h N pa.1.1
  have lm := (c.law h F).mp pa.1
  obtain ⟨t,lt,et⟩ := z.sumLaw lm lm
  obtain ⟨B,ct⟩ := fromCuts h N lt.1
  obtain ⟨v,⟨_,xv⟩,_⟩ := ct.code.2 X (subRefl X)
  have one := cutMassAt h c lm pa.2
  refine ⟨B,v,(ct.law h F).mpr lt,xv,(matchPlus h one one (cutMassAt h ct lt xv)).mpr ?_⟩
  rw [et X (subRefl X)]
  exact Mass.sum _ _

theorem unitIntegral (h : d.Inputs K) (hl : d.fair L) {R : M → M → Prop}
    (e : d.integral d.C L R v) : le v d.I := by
  obtain ⟨_,_,_,_,_,least⟩ := e
  exact least _ h.unitCode.1 (fun _ ⟨_,nn,lo⟩ => lowerUnit h hl.1 nn lo)

theorem constBoundary (h : d.Inputs K) (hl : d.fair L) : ¬ d.Integration L := by
  intro i
  obtain ⟨A,u,la,au,add⟩ := doubled h h.prior
  obtain ⟨G,eg,eq⟩ := h.zf.graphSet (A := d.C) (B := d.Y)
    (fun x y => E x d.C ∧ E y d.Y)
    (fun hx hy => Form.both (Form.mem hx (Form.param _)) (Form.mem hy (Form.param _)))
    (fun _ _ t => t)
  have ae : d.AE L (fun x => read A (ap G x) u) := by
    have bz := (bor822 h _).mp (IU822Internal.zf_borel_empty (zf822 h.zf) (zero822 h.zf))
    exact ⟨d.z,bz,hl.1.1.2.1,fun x xc _ =>
      ⟨d.Y,fun y => ((eq x y).trans (and_iff_right xc)).symm,au⟩⟩
  have bound := unitIntegral h hl (i.const A la G eg u add.2.2.1 ae)
  exact h.one_ne_zero ((cancel h _ _ _ add).1.mp bound)

theorem atZeroOne (h : d.Inputs K) {A X u : M} (l : d.law (allY X) A)
    (xu : ap A X u) (full : ∀ x, E x X → ap f x d.I) :
    d.lower X A f d.z u := by
  have nu := (apTyped l.1.1 xu).2
  let R (i y : M) := (i = d.z ∧ y = d.O) ∨ (i = d.o ∧ y = u)
  have dr : Binary R := fun hi hy =>
    Form.either (Form.both (Form.equal hi (Form.param _)) (Form.equal hy (Form.param _)))
      (Form.both (Form.equal hi (Form.param _)) (Form.equal hy (Form.param _)))
  obtain ⟨s,fs,es⟩ := collect h.zf d.b d.num R dr (by
    intro i ib
    rcases (bit h.zf i).mp ib with rfl|rfl
    · exact ⟨d.O,.inl ⟨rfl,rfl⟩,fun _ q =>
        (q.resolve_right (fun t => diff h.zf t.1)).2⟩
    · exact ⟨u,.inr ⟨rfl,rfl⟩,fun _ q =>
        (q.resolve_left (fun t => diff h.zf t.1.symm)).2⟩) (by
      rintro _ _ _ (⟨_,rfl⟩|⟨_,rfl⟩)
      · exact h.zero
      · exact nu)
  have sz := (es d.z d.O).mpr ⟨(bit h.zf _).mpr (.inl rfl),.inl ⟨rfl,rfl⟩⟩
  have so := (es d.o u).mpr ⟨(bit h.zf _).mpr (.inr rfl),.inr ⟨rfl,rfl⟩⟩
  refine ⟨nu,d.o,d.b,s,u,h.unitCode.2.1,h.zf.two,fs,sz,so,?_,?_⟩
  · intro i io
    have iz := ((h.zf.one i).mp io).resolve_left (fun iz => (h.zf.empty i).mp iz)
    subst i
    exact ⟨d.o,d.O,u,u,h.zf.one,sz,so,⟨X,fun x =>
      ⟨fun xx => ⟨xx,d.I,d.o,full x xx,h.unitCode.2.1,io⟩,And.left⟩,xu⟩,plusZero h nu⟩
  · intro i j a ij ia
    let I : NatI h.zf := ⟨i,ij.2.1⟩
    have e := addUnique h.zf ij (addVal h.zf 0 I)
    rw [zero_add] at e
    exact e.symm ▸ ia

theorem squareBoundary (h : d.Inputs K) (hl : d.fair L) : ¬ d.SquareAnalysis L := by
  intro s
  obtain ⟨A,u,la,au,add⟩ := doubled h hl.1
  obtain ⟨G,eg,eq⟩ := h.zf.graphSet (A := d.C) (B := d.C)
    (fun x y => E x d.C ∧ E y d.C)
    (fun hx hy => Form.both (Form.mem hx (Form.param _)) (Form.mem hy (Form.param _)))
    (fun _ _ t => t)
  obtain ⟨a,ha⟩ := integrateSections h hl.1.1 la (ap G) (fun x y => Form.apDef (Form.param _) x y)
    (fun _ _ xy => (apTyped eg xy).2)
  obtain ⟨b,hb⟩ := integrateSections h la hl.1.1 (fun y x => ap G x y)
    (fun y x => Form.apDef (Form.param _) x y) (fun _ _ xy => (apTyped eg xy).1)
  have ab := s.fubini A la G eg a b ha hb
  obtain ⟨f,_,ef,nb,bound,_⟩ := hb
  have full : ∀ t, E t d.C → ap f t d.I := fun t tc =>
    (ef _ _ tc).mpr ⟨d.C,fun x => ((eq x t).trans (and_iff_left tc)).symm,hl.1.2⟩
  have ub := bound _ ⟨d.z,h.zf.inductiveNat.1,atZeroOne h la au full⟩
  have bi : le b d.I := ab ▸ unitIntegral h hl ha
  exact h.one_ne_zero ((cancel h _ _ _ add).1.mp (Data.num_le_trans nb add.2.2.1 ub bi))
end
end IU841.Link
