import IU892DPairStep

/-! The internal enumerations of finite scripts, binary words and pairs.
The same pair enumeration supplies every digit and the final length-index
lookup. All three graphs have domain exactly the model's omega. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests.Pairing
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w d t u J R H k y z : M}

theorem levels (Z : ZF M) (hw : Omega w) (ht : Scripts t w) (hu : PowerOf u w t)
    (hd : ProductOf d w w) (hJ : MapTo J w d) (onto : ∀ p, p ∈ₘ d → ∃ k, Get J k p) :
    ∃ R, MapTo R w u ∧ ∀ n X, Get R n X → Level X n w := by
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  have hzt := (ht z).mpr ⟨z,hzw,hz.map w⟩
  obtain ⟨X₀,hX₀,h₀⟩ := Z.makeMap w t (fun e => e sndV = e (par z))
    (by apply D.eq) (fun _ _ => ⟨z,⟨hzt,rfl⟩,fun _ h => h.2⟩)
  change ∀ k x, Get X₀ k x → x = z at h₀
  have empty : Level X₀ z w := by
    intro x
    constructor
    · rintro ⟨k,hk⟩
      have e := h₀ k x hk
      subst x
      exact hz.map w
    · intro h
      obtain ⟨a,ha⟩ := hX₀.total hzw
      have e := h₀ z a ha
      subst a
      have ex := Z.mapExt h.1 (hz.map w).1 (fun i hi => (hz i hi).elim)
      subst x
      exact ⟨z,ha⟩
  obtain ⟨F,hF,hA⟩ := advance Z hw ht hu hd hJ
  obtain ⟨R,hR,hc⟩ := iterate Z hw hz hzw ((hu X₀).mpr hX₀) hF
  have atLevel : ∀ n, n ∈ₘ w → ∀ X, Get R n X → Level X n w := by
    refine hw.induct Z (fun e => ∀ X, Get (e (param R)) (e arg) X →
      Level X (e arg) (e (param w))) ?_ ?_ ?_
    · apply D.all; apply D.imp; apply D.Get; apply levelD
    · intro n hn X hX
      have e := Z.uniqEmpty hn hz
      subst n
      have e' : X = X₀ := hR.single hX hc.1
      subst X
      exact empty
    · intro n m hn hm ih Y hY
      obtain ⟨X,hX⟩ := hR.total hn
      obtain ⟨Y',hY'⟩ := hF.total (hR.range hX)
      have e : Y = Y' := hR.single hY (hc.2 n m X Y' hX hm hY')
      subst Y'
      exact level_step Z hd hJ onto ((hu X).mp (hR.range hX)) ((hu Y).mp (hR.range hY))
        (hA X Y hY') (ih X hX) hm
  exact ⟨R,hR,fun n X e => atLevel n (hR.1.domain e) X e⟩

def Lookup (J R k y : M) : Prop :=
  ∃ p n i X, Get J k p ∧ OP p n i ∧ Get R n X ∧ Get X i y

theorem lookupD (J R k y : α) :
    D fun v : α → M => Lookup (v J) (v R) (v k) (v y) := by
  unfold Lookup
  apply D.ex; apply D.ex; apply D.ex; apply D.ex
  apply D.conj; apply D.Get; apply D.conj; apply D.OP; apply D.conj; apply D.Get; apply D.Get

theorem lookup_unique (hu : PowerOf u w t) (hJ : MapTo J w d) (hR : MapTo R w u)
    (hy : Lookup J R k y) (hz : Lookup J R k z) : y = z := by
  obtain ⟨p,n,i,X,hp,ep,hX,h⟩ := hy
  obtain ⟨q,m,j,Y,hq,eq,hY,g⟩ := hz
  have e := hJ.single hq hp
  subst q
  obtain ⟨rfl,rfl⟩ := ep.inj eq
  have e := hR.single hY hX
  subst Y
  exact ((hu X).mp (hR.range hX)).single h g

theorem scripts (Z : ZF M) (hw : Omega w) (ht : Scripts t w)
    (hd : ProductOf d w w) (hJ : MapTo J w d) (onto : ∀ p, p ∈ₘ d → ∃ k, Get J k p) :
    ∃ H, MapTo H w t ∧ ∀ s, s ∈ₘ t → ∃ i, Get H i s := by
  obtain ⟨u,hu⟩ := Z.maps w t
  obtain ⟨R,hR,hl⟩ := levels Z hw ht hu hd hJ onto
  obtain ⟨H,hH,h⟩ := Z.makeMap w t
    (fun e => Lookup (e (par J)) (e (par R)) (e fstV) (e sndV)) (by apply lookupD) (by
      intro k hk
      obtain ⟨p,hp⟩ := hJ.total hk
      obtain ⟨n,i,hn,hi,ep⟩ := (hd p).mp (hJ.range hp)
      obtain ⟨X,hX⟩ := hR.total hn
      have hx := (hu X).mp (hR.range hX)
      obtain ⟨y,hy⟩ := hx.total hi
      have l : Lookup J R k y := ⟨p,n,i,X,hp,ep,hX,hy⟩
      exact ⟨y,⟨hx.range hy,l⟩,fun _ h' => lookup_unique hu hJ hR h'.2 l⟩)
  change ∀ k y, Get H k y → Lookup J R k y at h
  refine ⟨H,hH,fun s hs => ?_⟩
  obtain ⟨n,hn,hs'⟩ := (ht s).mp hs
  obtain ⟨X,hX⟩ := hR.total hn
  obtain ⟨i,hi⟩ := (hl n X hX s).mpr hs'
  have hiw := ((hu X).mp (hR.range hX)).1.domain hi
  obtain ⟨p,ep⟩ := Z.op n i
  obtain ⟨k,hk⟩ := onto p (hd.get hn hiw ep)
  obtain ⟨y,hy⟩ := hH.total (hJ.1.domain hk)
  have l : Lookup J R k s := ⟨p,n,i,X,hk,ep,hX,hi⟩
  exact ⟨k,lookup_unique hu hJ hR (h k y hy) l ▸ hy⟩

theorem words (Z : ZF M) (hw : Omega w) (ht : Scripts t w)
    (hH : MapTo H w t) (onto : ∀ s, s ∈ₘ t → ∃ i, Get H i s) :
    ∃ W, Graph W w ∧ ∀ s, (∃ i, Get W i s) ↔ Word s w := by
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨b,hb⟩ := Z.bin
  have word0 : Word z w := ⟨b,z,hb,hzw,hz.map b⟩
  have hzt := (ht z).mpr ⟨z,hzw,hz.map w⟩
  obtain ⟨W,hW,h⟩ := Z.makeMap w t (fun e => ∃ x, Get (e (par H)) (e fstV) x ∧
    ((Word x (e (par w)) ∧ e sndV = x) ∨ (¬ Word x (e (par w)) ∧ e sndV = e (par z))))
    (by
      apply D.ex; apply D.conj; apply D.Get; apply D.disj
      apply D.conj; apply D.Word; apply D.eq
      apply D.conj; apply D.neg; apply D.Word; apply D.eq)
    (by
      intro i hi
      obtain ⟨s,hs⟩ := hH.total hi
      change ∃! y, y ∈ₘ t ∧ ∃ x, Get H i x ∧
        ((Word x w ∧ y = x) ∨ (¬ Word x w ∧ y = z))
      by_cases h : Word s w
      · refine ⟨s,⟨hH.range hs,s,hs,.inl ⟨h,rfl⟩⟩,?_⟩
        rintro y ⟨_,x,hx,he⟩
        have e := hH.single hx hs
        subst x
        exact (he.resolve_right (fun k => k.1 h)).2
      · refine ⟨z,⟨hzt,s,hs,.inr ⟨h,rfl⟩⟩,?_⟩
        rintro y ⟨_,x,hx,he⟩
        have e := hH.single hx hs
        subst x
        exact (he.resolve_left (fun k => h k.1)).2)
  change ∀ i y, Get W i y → ∃ x, Get H i x ∧
    ((Word x w ∧ y = x) ∨ (¬ Word x w ∧ y = z)) at h
  refine ⟨W,hW.1,fun s => ?_⟩
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨x,_,⟨hx,e⟩|⟨_,e⟩⟩ := h i s hi
    · exact e.symm ▸ hx
    · exact e.symm ▸ word0
  · intro hs
    obtain ⟨a,n,ha,hn,gs⟩ := id hs
    have hst := (ht s).mpr ⟨n,hn,gs.1,fun _ _ g => ha.subOmega Z hw _ (gs.range g)⟩
    obtain ⟨i,hi⟩ := onto s hst
    obtain ⟨y,hy⟩ := hW.total (hH.1.domain hi)
    obtain ⟨x,hx,he⟩ := h i y hy
    have e := hH.single hx hi
    subst x
    exact ⟨i,(he.resolve_right (fun k => k.1 hs)).2 ▸ hy⟩

theorem enumerations (Z : ZF M) (hw : Omega w) :
    ∃ W J H, Graph W w ∧ (∀ s, (∃ i, Get W i s) ↔ Word s w) ∧ Graph J w ∧
      (∀ p, (∃ k, Get J k p) ↔ ∃ i j, i ∈ₘ w ∧ j ∈ₘ w ∧ OP p i j) ∧
      Graph H w ∧ ∀ s, (∃ i, Get H i s) ↔ ∃ n, n ∈ₘ w ∧ MapTo s n w := by
  obtain ⟨d,J,hd,hJ,hp⟩ := pairs Z hw
  obtain ⟨t,ht⟩ := scripts_set Z hw
  obtain ⟨H,hH,hs⟩ := scripts Z hw ht hd hJ hp
  obtain ⟨W,hW,hw'⟩ := words Z hw ht hH hs
  exact ⟨W,J,H,hW,hw',hJ.1,fun p => Iff.trans ⟨fun ⟨_,g⟩ => hJ.range g,hp p⟩ (hd p),
    hH.1,fun s => Iff.trans ⟨fun ⟨_,g⟩ => hH.range g,hs s⟩ (ht s)⟩

#check enumerations
#print axioms levels
#print axioms lookupD
#print axioms lookup_unique
#print axioms scripts
#print axioms words
#print axioms enumerations
end IU.SmallTests.Pairing
