import IU844Separation
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c q Y τ B A g h E f S D : M}
set_option maxHeartbeats 8000000

/-- A sequence of compact sets, enumerated by codes of histories. -/
def Bank (w c q τ B : M) : Prop :=
  Graph B w ∧ ∀ i K, i ∈ᵐ w → App B i K → Compact w c K ∧ Small q τ K

def Outside (w c B A : M) : Prop :=
  ∀ t, t ∈ᵐ A ↔ t ∈ᵐ c ∧ ∀ i K, i ∈ᵐ w → App B i K → ¬ t ∈ᵐ K

def Reads (w B t v : M) : Prop :=
  Maps v w w ∧ ∀ i K n, App B i K → App v i n → LeastSep w t K n

def ReadsAll (w B A g : M) : Prop :=
  Graph g A ∧ ∀ t v, t ∈ᵐ A → App g t v → Reads w B t v

def ContinuousRead (w A g : M) : Prop :=
  ∀ t v m, t ∈ᵐ A → App g t v → m ∈ᵐ w → ∃ j, j ∈ᵐ w ∧
    ∀ u v', u ∈ᵐ A → App g u v' → PrefixEq t u j → PrefixEq v v' m

def EventualLE (w v h : M) : Prop :=
  ∃ j, j ∈ᵐ w ∧ ∀ i a b, i ∈ᵐ w → Sub j i → App v i a → App h i b → Sub a b

def Exceptional (w A g h E : M) : Prop :=
  ∀ t, t ∈ᵐ E ↔ t ∈ᵐ A ∧ ∃ v, App g t v ∧ ¬ EventualLE w v h

def SelectedHulls (w c B h f S : M) : Prop :=
  Graph S w ∧ ∀ i k K n V, App f i k → App B k K → App h k n → App S i V → Hull c K n V

def Limsup (w c S D : M) : Prop :=
  ∀ t, t ∈ᵐ D ↔ t ∈ᵐ c ∧ ∀ j, j ∈ᵐ w → ∃ i V, i ∈ᵐ w ∧ Sub j i ∧ App S i V ∧ t ∈ᵐ V

theorem Bank.outside (b : Bank w c q τ B) (zf : ZF M) (hw : Omega w)
    (hq : Maps q c Y) (ht : FullLaw w Y τ) :
    ∃ A U, Outside w c B A ∧ Diff c A U ∧ Small q τ U := by
  obtain ⟨A,hA⟩ := zf.sep (fun t => ∀ i K, i ∈ᵐ w → App B i K → ¬ t ∈ᵐ K) c (by inside)
  obtain ⟨U,hU⟩ := zf.diff c A
  let R := fun i t => ∃ K, App B i K ∧ t ∈ᵐ K
  have dR : Internal₂ R := by
    intro α x y hx hy
    unfold R
    inside
  refine ⟨A,U,hA,hU,Small.cover zf hw hq ht R dR ?_ (fun x hx => ((hU x).1 hx).1) ?_⟩
  · intro i hi
    obtain ⟨K,app⟩ := b.1.total hi
    refine ⟨K,(b.2 i K hi app).2,?_⟩
    rintro t _ ⟨L,hl,ht'⟩
    exact b.1.unique hl app ▸ ht'
  · intro t hu
    obtain ⟨hc,na⟩ := (hU t).1 hu
    by_contra bad
    exact na ((hA t).2 ⟨hc,fun i K hi app hk => bad ⟨i,hi,K,app,hk⟩⟩)

namespace FO
variable {α : Type} {x y z : (α → M) → M}
theorem separate (hx : TermD x) (hy : TermD y) (hz : TermD z) :
    PredD (fun v => Separate (x v) (y v) (z v)) := by
  unfold Separate
  repeat' first | apply FO.pref | in_step
theorem leastSep (w : M) (hx : TermD x) (hy : TermD y) (hz : TermD z) :
    PredD (fun v => LeastSep w (x v) (y v) (z v)) := by
  unfold LeastSep Sub
  repeat' first | apply FO.separate | in_step
end FO

theorem Bank.existsRead (b : Bank w c q τ B) (zf : ZF M) (hw : Omega w)
    (hc : Cantor w c) (ha : Outside w c B A) : ∃ g, ReadsAll w B A g := by
  have d : Internal₂ (Reads w B) := by
    intro α x y hx hy
    unfold Reads
    repeat' first | apply FO.maps | apply FO.leastSep | in_step
  have tot : ∀ t, t ∈ᵐ A → ∃! v, Reads w B t v := by
    intro t ht
    obtain ⟨tc,tk⟩ := (ha t).1 ht
    let R := fun i n => ∃ K, App B i K ∧ LeastSep w t K n
    have dR : Internal₂ R := by
      intro α x y hx hy
      unfold R
      repeat' first | apply FO.leastSep | in_step
    have tt : ∀ i, i ∈ᵐ w → ∃! n, R i n := by
      intro i hi
      obtain ⟨K,hK⟩ := b.1.total hi
      obtain ⟨n,hn,un⟩ := (b.2 i K hi hK).1.least zf hw hc tc (tk i K hi hK)
      refine ⟨n,⟨K,hK,hn⟩,?_⟩
      rintro m ⟨L,hL,hm⟩
      obtain rfl := b.1.unique hK hL
      exact un m hm
    obtain ⟨v,hv,rv⟩ := zf.graphOf R w dR tt
    have read : Reads w B t v := by
      refine ⟨⟨hv,?_⟩,?_⟩
      · intro i n _ h
        obtain ⟨_,_,_,hl⟩ := (rv i n).1 h
        exact hl.1
      · intro i K n hk hn
        obtain ⟨_,L,hl,hs⟩ := (rv i n).1 hn
        obtain rfl := b.1.unique hk hl
        exact hs
    refine ⟨v,read,?_⟩
    intro u hu
    refine zf.graph_ext hu.1.1 hv ?_
    intro i hi n
    obtain ⟨K,hk⟩ := b.1.total hi
    constructor
    · exact fun h => (rv i n).2 ⟨hi,K,hk,hu.2 i K n hk h⟩
    · intro h
      obtain ⟨m,hm⟩ := hu.1.1.total hi
      have e := (tt i hi).unique ⟨K,hk,hu.2 i K m hk hm⟩ ((rv i n).1 h).2
      exact e ▸ hm
  obtain ⟨g,hg,r⟩ := zf.graphOf (Reads w B) A d tot
  exact ⟨g,hg,fun t v _ app => ((r t v).1 app).2⟩

theorem ReadsAll.continuous (r : ReadsAll w B A g) (zf : ZF M) (hw : Omega w)
    (hb : Graph B w) : ContinuousRead w A g := by
  intro t v m ht hv hm
  have rv := r.2 t v ht hv
  have d : Internal₂ (App v) := fun hx hy => FO.app (FO.const _) hx hy
  have bounds : ∀ i, i ∈ᵐ m → ∃ k, k ∈ᵐ w ∧ App v i k := by
    intro i hi
    have hiw := zf.natSub hw hm i hi
    obtain ⟨k,hk⟩ := rv.1.1.total hiw
    exact ⟨k,rv.1.2 i k hiw hk,hk⟩
  obtain ⟨j,hj,cover⟩ := zf.finiteBound hw hm (App v) d bounds
  refine ⟨j,hj,?_⟩
  intro u v' hu hv' e i hi n
  have ru := r.2 u v' hu hv'
  obtain ⟨k,hk,app⟩ := cover i hi
  have hiw := zf.natSub hw hm i hi
  obtain ⟨K,hK⟩ := hb.total hiw
  obtain ⟨l,hl⟩ := ru.1.1.total hiw
  have mk := (rv.2 i K k hK app).localConst zf hw (e.shorten (zf.transitiveNat hw hj k hk))
  have ml := ru.2 i K l hK hl
  obtain rfl := zf.extSub (mk.2.2 l ml.1 ml.2.1) (ml.2.2 k mk.1 mk.2.1)
  exact ⟨fun a => rv.1.1.unique app a ▸ hl,fun a => ru.1.1.unique hl a ▸ app⟩

theorem SelectedHulls.small (sel : SelectedHulls w c B h f S) (zf : ZF M) (hw : Omega w)
    (hq : Maps q c Y) (ht : FullLaw w Y τ) (hb : Bank w c q τ B)
    (ha : Outside w c B A) (r : ReadsAll w B A g) (mh : Maps h w w)
    (ex : Exceptional w A g h E) (ne : Small q τ E)
    (mf : Maps f w w) (inj : InjectiveGraph f) (lim : Limsup w c S D) :
    Small q τ D := by
  obtain ⟨A',U,ha',hd,nu⟩ := hb.outside zf hw hq ht
  obtain rfl := zf.ext A A' fun t => (ha t).trans (ha' t).symm
  refine Small.union_cover zf hq ht nu ne ?_
  intro t htD
  obtain ⟨tc,inf⟩ := (lim t).1 htD
  by_cases tA : t ∈ᵐ A
  · right
    obtain ⟨v,hv⟩ := r.1.total tA
    refine (ex t).2 ⟨tA,v,hv,?_⟩
    rintro ⟨n,hn,le⟩
    obtain ⟨j,hj,late⟩ := inj.escape zf hw mf hn
    obtain ⟨i,V,hi,hji,app,htV⟩ := inf j hj
    obtain ⟨k,hk⟩ := mf.1.total hi
    have kw := mf.2 i k hi hk
    obtain ⟨K,hK⟩ := hb.1.total kw
    obtain ⟨a,va⟩ := (r.2 t v tA hv).1.1.total kw
    obtain ⟨l,hl⟩ := mh.1.total kw
    have ls := (r.2 t v tA hv).2 k K a hK va
    exact ls.miss (le k a l kw (late i k hi hji hk) va hl) (sel.2 i k K l V hk hK hl app) htV
  · exact .inl ((hd t).2 ⟨tc,tA⟩)

end IU844
