import IU844Finite
import IU844Tail

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c K t u n m V : M}
set_option maxHeartbeats 6200000

theorem PrefixEq.symm (h : PrefixEq t u n) : PrefixEq u t n :=
  fun i hi x => (h i hi x).symm

theorem PrefixEq.trans {v : M} (h : PrefixEq t u n) (g : PrefixEq u v n) :
    PrefixEq t v n := fun i hi x => (h i hi x).trans (g i hi x)

theorem PrefixEq.shorten (h : PrefixEq t u n) (s : Sub m n) : PrefixEq t u m :=
  fun i hi => h i (s i hi)

theorem Cantor.graph (hc : Cantor w c) (ht : t ∈ᵐ c) : Graph t w := by
  obtain ⟨b,_,h⟩ := hc
  exact ((h t).1 ht).1

def Separate (t K n : M) : Prop := ∀ u, u ∈ᵐ K → ¬ PrefixEq t u n
def LeastSep (w t K n : M) : Prop :=
  n ∈ᵐ w ∧ Separate t K n ∧ ∀ j, j ∈ᵐ w → Separate t K j → Sub n j

def Clopen (w c V : M) : Prop :=
  OpenSet w c V ∧ ∃ D, Diff c V D ∧ OpenSet w c D

def Hull (c K n V : M) : Prop :=
  ∀ t, t ∈ᵐ V ↔ t ∈ᵐ c ∧ ∃ u, u ∈ᵐ K ∧ PrefixEq t u n

theorem Hull.neighborhood (h : Hull c K n V) (zf : ZF M)
    (hk : Sub K c) (hn : n ∈ᵐ w) : Clopen w c V ∧ Sub K V := by
  obtain ⟨D,hD⟩ := zf.diff c V
  refine ⟨⟨⟨fun a ha => ((h a).1 ha).1,?_⟩,D,hD,fun a ha => ((hD a).1 ha).1,?_⟩,?_⟩
  · intro a ha
    obtain ⟨_,x,hx,p⟩ := (h a).1 ha
    exact ⟨n,hn,fun b hb e => (h b).2 ⟨hb,x,hx,e.symm.trans p⟩⟩
  · intro a ha
    obtain ⟨hac,hav⟩ := (hD a).1 ha
    refine ⟨n,hn,?_⟩
    intro b hb e
    apply (hD b).2
    refine ⟨hb,fun h' => hav ?_⟩
    obtain ⟨_,x,hx,p⟩ := (h b).1 h'
    exact (h a).2 ⟨hac,x,hx,e.trans p⟩
  · exact fun x hx => (h x).2 ⟨hk x hx,x,hx,.refl _ _⟩

theorem ZF.hull (zf : ZF M) (c K n : M) : ∃ V, Hull c K n V := by
  apply zf.sep (fun x => ∃ u, u ∈ᵐ K ∧ PrefixEq x u n) c
  repeat' first | apply FO.pref | in_step

theorem LeastSep.miss (h : LeastSep w t K n) (le : Sub n m) (hu : Hull c K m V) :
    ¬ t ∈ᵐ V := by
  intro ht
  obtain ⟨_,u,hk,p⟩ := (hu t).1 ht
  exact h.2.1 u hk (p.shorten le)

theorem Compact.separates (hk : Compact w c K) (zf : ZF M)
    (hw : Omega w) (hc : Cantor w c) (ht : t ∈ᵐ c) (nt : ¬ t ∈ᵐ K) :
    ∃ n, n ∈ᵐ w ∧ Separate t K n := by
  let R := fun i x => ¬ PrefixEq t x i
  have dR : Internal₂ R := by
    intro α a b ha hb
    unfold R
    repeat' first | apply FO.pref | in_step
  obtain ⟨f,hf,rep⟩ := zf.boundedGraph R w c dR
  obtain ⟨P,hp⟩ := zf.power c
  have mf : Maps f w P := ⟨hf,fun i U hi hu =>
    (hp U).2 fun x hx => (((rep i hi U).1 hu x).1 hx).1⟩
  obtain ⟨U,hu⟩ := zf.image mf w
  have op : ∀ V, V ∈ᵐ U → OpenSet w c V := by
    intro D hd
    obtain ⟨i,hi,app⟩ := (hu D).1 hd
    have read := (rep i hi D).1 app
    refine ⟨(hp D).1 (mf.2 i D hi app),?_⟩
    intro x hx
    refine ⟨i,hi,fun y hy p => (read y).2 ⟨hy,?_⟩⟩
    exact fun g => ((read x).1 hx).2 (g.trans p.symm)
  have cov : Covers U K := by
    intro x hx
    by_contra miss
    have he : t = x := by
      refine zf.graph_ext (hc.graph ht) (hc.graph (hk.1 x hx)) ?_
      intro i hi v
      obtain ⟨j,s,hj⟩ := hw.1.2 i hi
      obtain ⟨D,app⟩ := hf.total hj
      have p : PrefixEq t x j := by
        by_contra h
        exact miss ⟨D,(hu D).2 ⟨j,hj,app⟩,((rep j hj D).1 app x).2 ⟨hk.1 x hx,h⟩⟩
      exact p i s.mem v
    exact nt (he.symm ▸ hx)
  obtain ⟨F,i,sub,hi,⟨e,he,_⟩,cover⟩ := hk.2 U op cov
  let Index := fun a j => ∃ D, App e a D ∧ App f j D
  have hIndex : Internal₂ Index := by
    intro α x y hx hy
    unfold Index
    inside
  have existsIndex : ∀ a, a ∈ᵐ i → ∃ j, j ∈ᵐ w ∧ Index a j := by
    intro a ha
    obtain ⟨D,hd⟩ := he.1.1.total ha
    obtain ⟨j,hj,aj⟩ := (hu D).1 (sub D (he.1.2 a D ha hd))
    exact ⟨j,hj,D,hd,aj⟩
  obtain ⟨b,hb,big⟩ := zf.finiteBound hw hi Index hIndex existsIndex
  refine ⟨b,hb,?_⟩
  intro x hx same
  obtain ⟨D,hd,hxD⟩ := cover x hx
  obtain ⟨a,ha,ad⟩ := he.2 D hd
  obtain ⟨j,hj,G,ag,fg⟩ := big a ha
  obtain rfl := he.1.1.unique ad ag
  have r := (rep j (zf.natSub hw hb j hj) D).1 fg
  exact ((r x).1 hxD).2 (same.shorten (zf.transitiveNat hw hb j hj))

theorem Compact.least (hk : Compact w c K) (zf : ZF M)
    (hw : Omega w) (hc : Cantor w c) (ht : t ∈ᵐ c) (nt : ¬ t ∈ᵐ K) :
    ∃! n, LeastSep w t K n := by
  obtain ⟨s,hs⟩ := zf.sep (Separate t K) w (by
    unfold Separate
    repeat' first | apply FO.pref | in_step)
  obtain ⟨j,hj,hj'⟩ := hk.separates zf hw hc ht nt
  obtain ⟨n,hn,mn⟩ := zf.minimum hw (s := s) (fun i hi => ((hs i).1 hi).1)
    ⟨j,(hs j).2 ⟨hj,hj'⟩⟩
  obtain ⟨hn',p⟩ := (hs n).1 hn
  refine ⟨n,⟨hn',p,fun i hi pi => mn i ((hs i).2 ⟨hi,pi⟩)⟩,?_⟩
  rintro k ⟨hk',q,le⟩
  exact zf.extSub (le n hn' p) (mn k ((hs k).2 ⟨hk',q⟩))

/-- The least separating length is locally constant on its full domain. -/
theorem LeastSep.localConst (h : LeastSep w t K n) (zf : ZF M) (hw : Omega w)
    (p : PrefixEq t u n) : LeastSep w u K n := by
  refine ⟨h.1,fun x hx hu => h.2.1 x hx (p.trans hu),?_⟩
  intro i hi hu
  rcases zf.comparable hw h.1 hi with le|le
  · exact le
  · exact h.2.2 i hi (fun x hx e => hu x hx ((p.shorten le).symm.trans e))

end IU844
