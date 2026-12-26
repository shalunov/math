import IU844Dyadic

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c coin F n m k j t Y a b f E X U H : M}
set_option maxHeartbeats 15000000

theorem ZF.greatest (zf : ZF M) (hw : Omega w) (hj : j ∈ᵐ w)
    (sub : Sub X j) (ne : InhabitedSet X) :
    ∃ i, i ∈ᵐ X ∧ ∀ l, l ∈ᵐ X → Sub l i := by
  let P := fun b => (∃ i, i ∈ᵐ b ∧ i ∈ᵐ X) →
    ∃ i, i ∈ᵐ b ∧ i ∈ᵐ X ∧ ∀ l, l ∈ᵐ b → l ∈ᵐ X → Sub l i
  have d : PredD (fun v : Fin 1 → M => P (v 0)) := by
    unfold P Sub
    inside
  have all : ∀ b, b ∈ᵐ w → P b := by
    refine zf.inductionOn hw P d ?_ ?_
    · rintro i e ⟨l,hl,_⟩
      exact absurd hl (e l)
    · rintro i k hi sk ih ⟨l,hl,hx⟩
      by_cases hit : i ∈ᵐ X
      · refine ⟨i,sk.mem,hit,?_⟩
        intro u hu _
        exact ((sk u).1 hu).elim (zf.transitiveNat hw hi u) (fun e => e.symm ▸ Sub.refl i)
      · have li := ((sk l).1 hl).resolve_right (fun e => hit (e ▸ hx))
        obtain ⟨q,hq,qx,maxq⟩ := ih ⟨l,li,hx⟩
        refine ⟨q,sk.sub q hq,qx,fun u hu ux => maxq u ?_ ux⟩
        exact ((sk u).1 hu).resolve_right (fun e => hit (e ▸ ux))
  obtain ⟨l,hl⟩ := ne
  obtain ⟨i,_,ix,mi⟩ := all j hj ⟨l,sub l hl,hl⟩
  exact ⟨i,ix,fun u ux => mi u (sub u ux) ux⟩

theorem FiniteLaw.union_le {P Q A B D r s d : M} (law : FiniteLaw w c E coin)
    (zf : ZF M) (hw : Omega w) (ha : App coin A a) (hb : App coin B b)
    (hu : Union A B D) (left : Sub a P) (right : Sub b Q) (sum : RSum w P Q d)
    (hr : App coin D r) (hds : Sub d s) : Sub r s := by
  have ad := law.2.1.domain ha
  have bd := law.2.1.domain hb
  obtain ⟨G,hg,ge⟩ := law.1.diff zf hw bd ad
  obtain ⟨v,app⟩ := law.2.1.total ge
  have hvg := law.mono zf hw (fun i hi => ((hg i).1 hi).1) app hb
  have dis : Disj A G := fun i ai gi => ((hg i).1 gi).2 ai
  have un : Union A G D := by
    intro i
    rw [hu i,hg i]
    by_cases h : i ∈ᵐ A <;> simp only [h,true_or,false_or,not_false_eq_true,and_true]
  have rsum := law.2.2.2.2.1 A G D a v r ad ge dis un ha app hr
  exact (rsum.mono sum left (hvg.trans right)).trans hds

def PaidUntil (c coin F j t n : M) : Prop :=
  ∀ H, InitialTail c F n j t H →
    ∃ a, App coin H a ∧ ∀ C d, Cylinder c t n C → App coin C d → Sub a d

def SingleBudget (w c coin F : M) : Prop :=
  ∀ i V t, i ∈ᵐ w → App F i V → t ∈ᵐ c → ∃ m H a d,
    Succ i m ∧ Horizontal c V t H ∧ App coin H a ∧ Dyadic w m d ∧ Sub a d

theorem paidUntil_empty (zf : ZF M) (hw : Omega w) (hf : Fair w c coin)
    (hj : j ∈ᵐ w) (hn : n ∈ᵐ w) (nj : ¬ n ∈ᵐ j) :
    PaidUntil c coin F j t n := by
  intro H hh
  have emp : EmptySet H := by
    intro r hr
    obtain ⟨_,i,V,ij,ni,_⟩ := (hh r).1 hr
    rcases (zf.natLE hw hn (zf.natSub hw hj i ij)).1 ni with g|rfl
    · exact nj (zf.transitiveNat hw hj i ij n g)
    · exact nj ij
  obtain ⟨E,be,law⟩ := hf.1.1
  have op : OpenSet w c H :=
    ⟨fun x hx => absurd hx (emp x),fun x hx => absurd hx (emp x)⟩
  obtain ⟨a,app⟩ := law.2.1.total (be.2.1 H op)
  have e := law.2.2.2.1 H a emp app
  exact ⟨a,app,fun _ _ _ _ r hr => absurd hr (e r)⟩

theorem InitialTail.next {G V A : M} (zf : ZF M) (hw : Omega w)
    (nj : n ∈ᵐ j) (sm : Succ n m) (gf : Graph F w)
    (app : App F n V) (hA : Horizontal c V t A)
    (hh : InitialTail c F n j t H) (hg : InitialTail c F m j t G) :
    Union A G H := by
  intro r
  rw [hh r,hA r,hg r]
  constructor
  · rintro ⟨rc,i,U,ij,ni,fi,ur⟩
    rcases (zf.natLE hw (gf.domain app) (gf.domain fi)).1 ni with g|rfl
    · have mi := (zf.natLE hw (zf.smem hw (gf.domain app) sm) (gf.domain fi)).2
        (zf.succBelow hw (gf.domain fi) sm g)
      exact .inr ⟨rc,i,U,ij,mi,fi,ur⟩
    · obtain rfl := gf.unique app fi
      exact .inl ⟨rc,ur⟩
  · rintro (⟨rc,ur⟩|⟨rc,i,U,ij,mi,fi,ur⟩)
    · exact ⟨rc,n,V,nj,.refl _,app,ur⟩
    · exact ⟨rc,i,U,ij,sm.sub.trans mi,fi,ur⟩

theorem SingleBudget.backward (budget : SingleBudget w c coin F)
    (zf : ZF M) (hw : Omega w) (hc : Cantor w c) (hf : Fair w c coin)
    (gf : Graph F w) (hj : j ∈ᵐ w) (ht : t ∈ᵐ c) (nj : n ∈ᵐ j)
    (sm : Succ n m) (paid : PaidUntil c coin F j t m) :
    PaidUntil c coin F j t n := by
  intro H hh
  have hn := zf.natSub hw hj n nj
  obtain ⟨V,app⟩ := gf.total hn
  obtain ⟨k,A,a,b,sk,hA,ca,db,ab⟩ := budget n V t hn app ht
  obtain rfl := zf.succUnique sm sk
  obtain ⟨G,hg⟩ := zf.sep
    (fun r => ∃ i U, i ∈ᵐ j ∧ Sub m i ∧ App F i U ∧ App U r t) c (by unfold Sub; inside)
  obtain ⟨g,cg,pg⟩ := paid G hg
  obtain ⟨C,d,hC,cd,dd⟩ := hf.2 n t hn ht
  obtain ⟨L,l,hL,cl,dl⟩ := hf.2 m t (zf.smem hw hn sm) ht
  obtain rfl := db.unique dl zf hw
  obtain ⟨u,plus,sub⟩ := hf.split zf hw hc hn sm dd db
  have un := InitialTail.next zf hw nj sm gf app hA hh hg
  obtain ⟨_,_,law⟩ := hf.1.1
  obtain ⟨P,hP,inP⟩ := law.1.union zf hw (law.2.1.domain ca) (law.2.1.domain cg)
  obtain rfl := zf.ext H P fun x => (un x).trans (hP x).symm
  obtain ⟨v,cv⟩ := law.2.1.total inP
  refine ⟨v,cv,?_⟩
  intro C' d' hC' cd'
  obtain rfl := zf.ext C C' fun x => (hC x).trans (hC' x).symm
  obtain rfl := law.2.1.unique cd cd'
  exact law.union_le zf hw ca cg un ab (pg L b hL cl) plus cv sub

theorem SingleBudget.geometric (budget : SingleBudget w c coin F)
    (zf : ZF M) (hw : Omega w) (hc : Cantor w c) (hf : Fair w c coin)
    (gf : Graph F w) : UniformTailBudget w c coin F := by
  intro n hn _
  obtain ⟨x,hx⟩ := hf.point zf hw
  obtain ⟨_,d,_,_,dd⟩ := hf.2 n x hn hx
  refine ⟨d,dd,?_⟩
  intro j t H hj ht hh
  have all : ∀ i, i ∈ᵐ w → PaidUntil c coin F j t i := by
    intro i hi
    by_contra bad
    obtain ⟨X,hX⟩ := zf.sep (fun k => ¬ PaidUntil c coin F j t k) j (by
      unfold PaidUntil InitialTail Sub Cylinder
      repeat' first | apply FO.pref | in_step)
    have ij : i ∈ᵐ j := Classical.byContradiction fun h => bad (paidUntil_empty zf hw hf hj hi h)
    obtain ⟨l,hl,maxl⟩ := zf.greatest hw hj (X := X) (fun k hk => ((hX k).1 hk).1)
      ⟨i,(hX i).2 ⟨ij,bad⟩⟩
    obtain ⟨lj,notl⟩ := (hX l).1 hl
    obtain ⟨m,s,hm⟩ := hw.1.2 l (zf.natSub hw hj l lj)
    apply notl
    apply budget.backward zf hw hc hf gf hj ht lj s
    by_cases mj : m ∈ᵐ j
    · by_contra notm
      exact zf.not_mem_self _ (maxl m ((hX m).2 ⟨mj,notm⟩) l s.mem)
    · exact paidUntil_empty zf hw hf hj hm mj
  obtain ⟨a,app,pa⟩ := all n hn H hh
  obtain ⟨C,b,hC,cb,db⟩ := hf.2 n t hn ht
  obtain rfl := dd.unique db zf hw
  exact ⟨a,app,pa C d hC cb⟩

end IU844
