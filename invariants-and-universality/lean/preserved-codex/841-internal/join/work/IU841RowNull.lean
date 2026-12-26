import IU841LayerValue
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}


theorem borelNull (h : d.Inputs K) (hl : d.fair L) (a : M) (az : ap L a d.O) :
    ∃ b, d.bor b ∧ ap L b d.O ∧ sub a b := by
  have z := zf842 h.zf
  have ac := (apTyped hl.1.1.1.1 az).1
  obtain ⟨t,ct⟩ := toCuts h (allNamed h.zf d.C) hl.1.1.1
  have lt := (ct.law h (z.fullField d.C)).mp hl.1.1
  obtain ⟨P,f,g,c⟩ := chart h
  obtain ⟨m,lm,tr⟩ := push h.zf lt c.toSubset
  obtain ⟨A,iA⟩ := z.inverseExists (fn842.mpr c.toGraph) a
  have rev : ∀ x y, ap g x y ↔ ap f y x :=
    fun _ _ => (c.reverse _ _).trans (c.forward _ _).symm
  have ia := invOther c.toGraph c.toSubset rev ac iA
  have ax := invInside c.toGraph iA
  have zero := (tr _ _ _ ax ia).mpr (ct.forward h az (matchZero h))
  obtain ⟨v,lv,hv⟩ := z.forgetBorel lm
  obtain ⟨s,B,U,bs,us,ba,au⟩ := z.rawBrackets (ad842 h.zf h.ad) c.space lv ax
  have e := lm.1.unique ((hv _ _).mp bs).2
    (z.nullSub (z.fullField P) lm zero (lv.1.typed bs).1.1 ba) (lv.1.typed bs).1.1
  subst s
  obtain ⟨bu,uz⟩ := (hv _ _).mp us
  obtain ⟨b,ib,bb⟩ := borF h c _ bu
  refine ⟨b,bb,ct.backward h ((tr _ _ _ bu.1 ib).mp uz) (matchZero h),?_⟩
  intro x xa
  obtain ⟨y,xy,ya⟩ := (ia _).mp xa
  exact (ib _).mpr ⟨_,xy,au _ ya⟩

theorem nullFamily (h : d.Inputs K) (hl : d.fair L) (R : M → M → Prop) (dR : Binary R)
    (zero : ∀ i, d.N i → read L (R i) d.O) :
    d.AE L (fun x => ∀ i, d.N i → ¬ R i x) := by
  let B (i a : M) := spec a (R i)
  have db : Binary B := by
    intro α i a hi ha
    apply Form.all
    exact Form.equiv (Form.mem (Form.varAt _) (Form.liftV ha))
      (dR (Form.liftV hi) (Form.varAt _))
  obtain ⟨f,ff,ef⟩ := collect h.zf d.w (allY d.C) B db (by
    intro i ni
    obtain ⟨a,ea,_⟩ := zero i ni
    exact ⟨a,ea,fun _ e => h.zf.unique e ea⟩) (by
    intro i a ni ea
    obtain ⟨b,eb,bz⟩ := zero i ni
    exact h.zf.unique eb ea ▸ (apTyped hl.1.1.1.1 bz).1)
  have z := zf842 h.zf
  have F := z.fullField d.C
  obtain ⟨u,uc,un⟩ := F.unions f (fn842.mpr ff)
  obtain ⟨m,c⟩ := toCuts h (allNamed h.zf d.C) hl.1.1.1
  have lm := (c.law h F).mp hl.1.1
  have uz := squeezeNull h c lm uc (fun i => geometricCut h lm (fn842.mpr ff) i un (by
    intro j a ja
    obtain ⟨b,eb,bz⟩ := zero _ j.nat
    have eq := h.zf.unique eb ((ef _ _).mp ja).2
    subst b
    have m0 : IU842.mass z m a = 0 := Mass.ext (z.valMass lm (c.forward h bz (matchZero h)))
    rw [m0]; exact Mass.nn _))
  obtain ⟨b,bb,bz,ub⟩ := borelNull h hl u uz
  refine ⟨b,bb,bz,?_⟩
  intro x _ nx i ni rx
  obtain ⟨a,⟨_,ia⟩,_⟩ := ff.2 i ni
  exact nx (ub _ ((un _).mpr ⟨i,a,ni,ia,(((ef _ _).mp ia).2 x).mpr rx⟩))

theorem zeroLayer (h : d.Inputs K) (hl : d.fair L) (val : Value d d.C L f d.O)
    (n : NatI h.zf) : read L (layer d.C f n.val d.z) d.O := by
  obtain ⟨u,p⟩ := layers h hl.1.1 f n
  obtain ⟨v,q⟩ := sumsExist h.zf p.trace
  have lo : approx h n v ≤ 0 := approxLe p q val (a := 0) (matchZero h)
  have e := (Mass.divZeroIff _ (denomPos h n)).mp (le_antisymm lo (Mass.nn _))
  have b := q.mono (NN.nextLe (denomPos h n))
  rw [q.next,q.zero,zero_add,e] at b
  obtain ⟨s,rd,ms⟩ := p.value 0
  rw [le_antisymm b (Mass.nn _)] at ms
  exact (matchBack h (matchZero h).2.1).unique ms (matchZero h) ▸ rd

theorem rowNull (h : d.Inputs K) (hl : d.fair L) (A : M) (_la : d.finite A)
    (B : M) (_eb : d.event B) (zero : d.row L A B d.O) :
    d.AE L (fun x => read A (ap B x) d.O) := by
  obtain ⟨f,ff,ef,val⟩ := zero
  have dl : Binary (fun i => layer d.C f i d.z) := by
    intro α i x hi hx
    apply Form.both (Form.mem hx (Form.param _))
    apply Form.ex
    apply Form.ex
    exact Form.both (Form.apDef (Form.param _) (Form.liftV (Form.liftV hx)) (Form.varAt _))
      (Form.both (Form.apDef (Form.varAt _) (Form.liftV (Form.liftV hi)) (Form.varAt _))
        (Form.mem (Form.param _) (Form.varAt _)))
  apply (nullFamily h hl (fun i => layer d.C f i d.z) dl
    (fun i ni => zeroLayer h hl val ⟨i,ni⟩)).mono
  intro x xc nx
  obtain ⟨y,⟨ny,xy⟩,_⟩ := ff.2 x xc
  have e := numZero h ny (by
    intro i a b ia _ t ta
    have ni := (apTyped ny.1.1 ia).1
    let l : NatI h.zf := ⟨a,(apTyped ny.1.1 ia).2⟩
    let k : NatI h.zf := ⟨t,natSub h.zf l.nat _ ta⟩
    have pos : 0 < l := lt_of_le_of_lt (NN.nonneg k) ta
    exact (nx _ ni ⟨xc,y,a,xy,ia,pos⟩).elim)
  exact (ef x _ xc).mp (e ▸ xy)
end
end IU841.Link
