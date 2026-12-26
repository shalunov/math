import IU892MCategory

/-! Cancellation for the model's nonnegative rational cuts. All
inductions and all cardinal comparisons use internal sets and graphs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

variable {w i j j' h h' d n t r b : M}

theorem SumNat.stepRight (Z : ZF M) (hsum : SumNat h i j) (hj : Succ j' j)
    (hh : Succ h' h) : SumNat h' i j' := by
  obtain ⟨z,o,u,a,v,s,f,hz,ho,hu,ha,hv,hs,hf,hinj,honto⟩ := hsum
  obtain ⟨p,hp⟩ := Z.op o j
  obtain ⟨v',hv'⟩ := Z.product u j'
  obtain ⟨s',hs'⟩ := Z.join a v'
  have hn : ¬ p ∈ₘ s := by
    intro hm
    rcases (hs p).mp hm with hm | hm
    · obtain ⟨x,_,hx,_,he⟩ := (ha p).mp hm
      exact Z.irrefl o ((he.inj hp).1 ▸ hx)
    · obtain ⟨_,y,_,hy,he⟩ := (hv p).mp hm
      exact Z.irrefl j ((he.inj hp).2 ▸ hy)
  have hadj (x : M) : x ∈ₘ s' ↔ x ∈ₘ s ∨ x = p := by
    rw [hs' x,hs x]
    constructor
    · rintro (hx|hx)
      · exact .inl (.inl hx)
      obtain ⟨l,m,hl,hm,he⟩ := (hv' x).mp hx
      rcases (hj m).mp hm with hm | rfl
      · exact .inl (.inr (hv.get hl hm he))
      · have e := (hu l).mp hl
        subst l
        exact .inr (Z.uniqOp he hp)
    · rintro ((hx|hx)|rfl)
      · exact .inl hx
      · obtain ⟨l,m,hl,hm,he⟩ := (hv x).mp hx
        exact .inr (hv'.get hl ((hj m).mpr (.inl hm)) he)
      · exact .inr (hv'.get ((hu o).mpr rfl) ((hj j).mpr (.inr rfl)) hp)
  obtain ⟨g,hg,he⟩ := Z.makeMap h' s' (fun e => Get (e (par f)) (e fstV) (e sndV) ∨
      e fstV = e (par h) ∧ e sndV = e (par p))
    (by apply D.disj; apply D.Get; apply D.conj; apply D.eq; apply D.eq) (by
      intro x hx
      change ∃! y, y ∈ₘ s' ∧ (Get f x y ∨ x = h ∧ y = p)
      rcases (hh x).mp hx with hx | rfl
      · obtain ⟨y,hy⟩ := hf.total hx
        refine ⟨y,⟨(hadj _).mpr (.inl (hf.range hy)),.inl hy⟩,?_⟩
        rintro v ⟨_,hv|⟨rfl,_⟩⟩
        · exact hf.single hv hy
        · exact (Z.irrefl _ hx).elim
      · refine ⟨p,⟨(hadj _).mpr (.inr rfl),.inr ⟨rfl,rfl⟩⟩,?_⟩
        rintro v ⟨_,hv|⟨_,rfl⟩⟩
        · exact (Z.irrefl _ (hf.1.domain hv)).elim
        · rfl)
  change ∀ x y, Get g x y → Get f x y ∨ x = h ∧ y = p at he
  refine ⟨z,o,u,a,v',s',g,hz,ho,hu,ha,hv',hs',hg,?_,?_⟩
  · intro x y l hx hy
    rcases he _ _ hx with hx | ⟨rfl,rfl⟩
    · rcases he _ _ hy with hy | ⟨_,rfl⟩
      · exact hinj _ _ _ hx hy
      · exact (hn (hf.range hx)).elim
    · rcases he _ _ hy with hy | ⟨e,_⟩
      · exact (hn (hf.range hy)).elim
      · exact e.symm
  · intro y hy
    rcases (hadj y).mp hy with hy | rfl
    · obtain ⟨x,hx⟩ := honto y hy
      have hxh := hf.1.domain hx
      obtain ⟨l,hl⟩ := hg.total ((hh x).mpr (.inl hxh))
      rcases he _ _ hl with e | ⟨rfl,_⟩
      · exact ⟨x,hf.single e hx ▸ hl⟩
      · exact (Z.irrefl _ hxh).elim
    · obtain ⟨l,hl⟩ := hg.total ((hh h).mpr (.inr rfl))
      rcases he _ _ hl with e | ⟨_,rfl⟩
      · exact (Z.irrefl _ (hf.1.domain e)).elim
      · exact ⟨h,hl⟩

theorem SumNat.existsIn (Z : ZF M) (hw : Omega w) (hi : i ∈ₘ w) (hj : j ∈ₘ w) :
    ∃ k, k ∈ₘ w ∧ SumNat k i j := by
  refine hw.induct Z (fun e => ∃ k, k ∈ₘ e (param w) ∧ SumNat k (e (param i)) (e arg))
    (by apply D.ex; apply D.conj; apply D.atom; apply D.SumNat) ?_ ?_ j hj
  · exact fun z hz => ⟨i,hi,Z.sumZero i hz⟩
  · rintro x y _ hxy ⟨k,hk,hki⟩
    obtain ⟨l,hl⟩ := Z.succ k
    exact ⟨l,hw.1.2 _ _ hk hl,hki.stepRight Z hxy hl⟩

theorem rat_two_below (Z : ZF M) (hw : Omega w) (ht : Binary t) (hd : d ∈ₘ w)
    (hn : Positive n) : ∃ q, q ∈ₘ w ∧ Positive q ∧ RatLess t q n d := by
  obtain ⟨h,hh,z,o,u,a,v,s,f,hz,ho,hu,ha,hv,hs,hf,hinj,honto⟩ :=
    SumNat.existsIn Z hw hd hd
  obtain ⟨z',o',hz',ho',ht'⟩ := ht
  have ez := Z.uniqEmpty hz' hz
  subst z'
  have eo : o' = o := Z.ext fun x => (ho' x).trans (ho x).symm
  subst o'
  have hprod : ProductOf s t d := by
    intro x
    rw [hs x]
    constructor
    · rintro (hx|hx)
      · obtain ⟨i,j,hi,hj,he⟩ := (ha x).mp hx
        exact ⟨i,j,(ht' i).mpr (.inl hi),hj,he⟩
      · obtain ⟨i,j,hi,hj,he⟩ := (hv x).mp hx
        exact ⟨i,j,(ht' i).mpr (.inr ((hu i).mp hi)),hj,he⟩
    · rintro ⟨i,j,hi,hj,he⟩
      rcases (ht' i).mp hi with hio | hio
      · exact .inl (ha.get hio hj he)
      · exact .inr (hv.get ((hu i).mpr hio) hj he)
  obtain ⟨q,hq⟩ := Z.succ h
  obtain ⟨l,hl⟩ := hn
  obtain ⟨b,hb⟩ := Z.product n q
  obtain ⟨g,hg,he⟩ := Z.makeMap s b (fun e => ∃ i, Get (e (par f)) i (e fstV) ∧
    OP (e sndV) (e (par l)) i)
    (by apply D.ex; apply D.conj; apply D.Get; apply D.OP) (by
      intro x hx
      obtain ⟨i,hi⟩ := honto x hx
      obtain ⟨p,hp⟩ := Z.op l i
      refine ⟨p,⟨hb.get hl ((hq i).mpr (.inl (hf.1.domain hi))) hp,i,hi,hp⟩,?_⟩
      rintro y ⟨_,j,hj,hy⟩
      have eq := hinj _ _ _ hi hj
      subst j
      exact Z.uniqOp hy hp)
  change ∀ x y, Get g x y → ∃ i, Get f i x ∧ OP y l i at he
  obtain ⟨p,hp⟩ := Z.op l h
  have hmem := (hq h).mpr (.inr rfl)
  refine ⟨q,hw.1.2 _ _ hh hq,⟨h,hmem⟩,s,b,hprod,hb,g,hg,?_,p,hb.get hl hmem hp,?_⟩
  · intro x y m hx hy
    obtain ⟨i,hi,hm⟩ := he _ _ hx
    obtain ⟨j,hj,hm'⟩ := he _ _ hy
    have eq := (hm.inj hm').2
    subst j
    exact hf.single hi hj
  · intro x hx
    obtain ⟨i,hi,heq⟩ := he _ _ hx
    have eq := (heq.inj hp).2
    subst i
    exact Z.irrefl _ (hf.1.domain hi)

theorem rat_less_step (Z : ZF M) (hj : Succ j i) (hd : Positive d) :
    RatLess i d j d := by
  obtain ⟨a,ha⟩ := Z.product i d
  obtain ⟨v,hv⟩ := Z.product j d
  obtain ⟨f,hf,he⟩ := Z.makeMap a v (fun e => e fstV = e sndV) (by apply D.eq) (by
    intro x hx
    obtain ⟨l,m,hl,hm,hx'⟩ := (ha x).mp hx
    exact ⟨x,⟨hv.get ((hj l).mpr (.inl hl)) hm hx',rfl⟩,fun _ h => h.2.symm⟩)
  change ∀ x y, Get f x y → x = y at he
  obtain ⟨l,hl⟩ := hd
  obtain ⟨p,hp⟩ := Z.op i l
  refine ⟨a,v,ha,hv,f,hf,fun _ _ _ h k => (he _ _ h).trans (he _ _ k).symm,
    p,hv.get ((hj i).mpr (.inr rfl)) hl hp,?_⟩
  intro x hx
  have eq := he _ _ hx
  subst x
  obtain ⟨m,_,hm,_,hk⟩ := (ha p).mp (hf.1.domain hx)
  exact Z.irrefl i ((hk.inj hp).1 ▸ hm)

/-- If adding a nonnegative cut leaves a unit cut unchanged then
the added cut is empty. A positive cut would contain 2/q. Repeated
addition then forces every numerator over this same q into r. -/
theorem AddCuts.cancel (Z : ZF M) (hw : Omega w) (hr : UnitCut r w)
    (hb : UnitCut b w) (hadd : AddCuts r r b w) : EmptySet b := by
  intro x hx
  obtain ⟨i,j,_,_,he⟩ := hb.1 _ hx
  obtain ⟨m,d,hm,hlt⟩ := hb.2.2 i j ⟨x,he,hx⟩
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨o,ho⟩ := Z.succ z
  obtain ⟨t,ht⟩ := Z.succ o
  have htw := hw.1.2 _ _ (hw.1.2 _ _ hzw ho) ht
  obtain ⟨q,hqw,hpos,hlt'⟩ := rat_two_below Z hw (t := t) ⟨z,o,hz,ho,ht⟩
    (hb.record hm).1.2.1 hlt.positive
  have htq := hb.2.1 t q m d ⟨htw,hqw,hpos⟩ hm hlt'
  have hall : EmptySet q ∨ Get r q q := by
    refine hw.induct Z (fun e => EmptySet (e arg) ∨ Get (e (param r)) (e arg) (e (param q)))
      (by apply D.disj; apply D.EmptySet; apply D.Get) ?_ ?_ q hqw
    · exact fun _ h => .inl h
    · intro u v hu hv ih
      obtain ⟨k,hk⟩ := Z.succ v
      have hvw := hw.1.2 _ _ hu hv
      have hsum := ((Z.sumZero u hz).stepRight Z ho hv).stepRight Z ht hk
      exact .inr ((hadd v q ⟨hvw,hqw,hpos⟩).mpr
        ⟨q,u,t,k,⟨hu,hqw,hpos⟩,htw,hw.1.2 _ _ hvw hk,ih,.inr htq,hsum,
          rat_less_step Z hk hpos⟩)
  obtain ⟨l,hl⟩ := hpos
  exact hall.elim (fun hz' => hz' _ hl) (fun h => Z.irrefl _ (hr.record h).2)

#check SumNat.stepRight
#check SumNat.existsIn
#check rat_two_below
#check rat_less_step
#check AddCuts.cancel
#print axioms SumNat.stepRight
#print axioms SumNat.existsIn
#print axioms rat_two_below
#print axioms rat_less_step
#print axioms AddCuts.cancel
end IU.SmallTests
