import IUResample
import IUTruncate

open Set Function Filter Topology
namespace InvariantsUniversality.ShaniFilter

variable {n : ℕ}

def prev (z : Low n) : Level n := ⟨z.val.1,valid_ok z.property⟩
def lowRel (z w : Low n) :=
  range (lower n z.val.1 z.val.2) = range (lower n w.val.1 w.val.2)
def shRel (z w : Level n) := Rel n z.val w.val

def HomB {A Y : Type} [MeasurableSpace A] [MeasurableSpace Y]
    (L : A → A → Prop) (R : Y → Y → Prop) (f : A → Y) :=
  Measurable f ∧ ∀ ⦃x y⦄, L x y → R (f x) (f y)

def Factors {A B Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace B] [MeasurableSpace Y] (L : B → B → Prop) (R : Y → Y → Prop)
    (u : A → B) (f : A → Y) :=
  ∃ D : Set B, MeasurableSet D ∧ D ∈ residual B ∧ ∃ h : D → Y,
    HomB (fun x y => L x.val y.val) R h ∧
    ∀ᵇ x, ∃ v : u x ∈ D, R (f x) (h ⟨u x,v⟩)

theorem noAgreement {k : ℕ} (hk : k < n+2) (D : Set (Level k)) (h : D → X n) :
    ¬ (∀ᵇ x : X n, ∃ v : trunc (Nat.le_of_lt_succ hk) (forget x) ∈ D,
       E x (h ⟨_,v⟩)) := by
  intro hs
  have h' := (pull (Homeomorph.prodAssoc (P n) Mat Mat)).eventually (upGeneric generic_X hs)
  obtain ⟨⟨p,a⟩,⟨va,hd⟩,hsec⟩ := takeGeneric
    (generic_lower.and (TauCeti.eventually_eventually_left_of_mem_residual h'))
  obtain ⟨⟨M,N⟩,⟨_,_,ne⟩,⟨v,v',e⟩,w,w',f⟩ := takeGeneric ((generic_pair va hd).and
    (((tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst).eventually hsec).and
      ((tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd).eventually hsec)))
  exact ne (Eq.trans e (Eq.symm f))

theorem noFactor {k : ℕ} (hk : k < n+2) :
    ¬ Factors shRel E (fun x : X n => trunc (Nat.le_of_lt_succ hk) (forget x)) id :=
  fun ⟨D,_,_,h,_,hs⟩ => noAgreement hk D h hs

variable {Y : Type} [MeasurableSpace Y] {R : Y → Y → Prop} {π : X n → Y} {g : Low n → Y}

def Agree (R : Y → Y → Prop) (g : Low n → Y) (p : P n) (b c : Mat) :=
  ∃ (v : Valid n p b) (w : Valid n p c), R (g ⟨(p,b),v⟩) (g ⟨(p,c),w⟩)

theorem independent (e : Equivalence R) (f : HomB E R π)
    (h : ∀ᵇ x, R (π x) (g (forget x))) :
    ∀ᵇ z : Raw n, Agree R g z.1 z.2.1 z.2.2 := by
  obtain ⟨G,_,hg,good⟩ := witness h
  filter_upwards [resample hg] with z hz
  obtain ⟨s,⟨p,a,T⟩,hx,hy,rfl,hb,hc⟩ := hz
  obtain ⟨vx,ex,hd⟩ := good _ hx
  obtain ⟨vy,ey,_⟩ := good _ hy
  obtain ⟨vb,eb,_⟩ := good _ hb
  obtain ⟨vc,ec,_⟩ := good _ hc
  have left : E ⟨_,vb⟩ ⟨_,vx⟩ := restrictEq hd (s.property false) rfl
  have right : E ⟨_,vc⟩ ⟨_,vy⟩ := restrictEq hd (s.property true) (by
    ext i; change (!(s.val i)) = false ↔ s.val i = true; simp)
  exact ⟨vb.1,vc.1,e.trans (e.trans (e.symm eb) (e.trans (f.2 left) ex))
    (e.symm (e.trans (e.symm ec) (e.trans (f.2 right) ey)))⟩

theorem diagram (e : Equivalence R) (f : HomB E R π) (hg : HomB lowRel R g)
    (h : ∀ᵇ x, R (π x) (g (forget x))) : Factors shRel R prev g := by
  obtain ⟨c,D,hm,hd,ht,whole⟩ := fixColumn (Q := Agree R g) (independent e f h)
  let W := D ∩ {p : P n | Distinct n p}
  let U : Set (Level n) := Subtype.val ⁻¹' W
  have hw : W ∈ residual (P n) := inter_mem hd ((distinct_gen n).mono fun _ h => h.1)
  have dense : DenseRange (Subtype.val : Level n → P n) :=
    (dense_of_mem_residual (distinct_gen n)).mono fun p hp => ⟨⟨p,hp.2⟩,rfl⟩
  have valid (p : U) : Valid n p.val.val c := by
    obtain ⟨_,_,v,_⟩ := takeGeneric (ht p.val.val p.property.1)
    exact v
  let put (p : U) : Low n := ⟨(p.val.val,c),valid p⟩
  refine ⟨U,(hm.inter (distinct_meas n)).preimage measurable_subtype_coe,
    downGeneric IsInducing.subtypeVal dense hw,g ∘ put,⟨hg.1.comp ?_,?_⟩,?_⟩
  · exact Measurable.subtype_mk
      ((measurable_subtype_coe.comp measurable_subtype_coe).prodMk measurable_const)
  · intro p q he
    obtain ⟨t,match'⟩ := match_level p.property.2 q.property.2 he
    obtain ⟨b,⟨v,_,l⟩,w,_,r⟩ := takeGeneric ((ht _ p.property.1).and
      ((pull t).eventually (ht _ q.property.1)))
    have eq : lowRel ⟨(p.val.val,b),v⟩ ⟨(q.val.val,t b),w⟩ := match' b
    exact e.trans (e.symm l) (e.trans (hg.2 eq) r)
  · have key : ∀ᵇ z : P n × Mat, z.1 ∈ W ∧ Agree R g z.1 z.2 c :=
      ((tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst).eventually
        (show ∀ᵇ p, p ∈ W from hw)).and whole
    have dl : DenseRange (Subtype.val : Low n → P n × Mat) :=
      (dense_of_mem_residual generic_lower).mono fun z hz => ⟨⟨z,hz.1⟩,rfl⟩
    filter_upwards [(downGeneric IsInducing.subtypeVal dl).eventually key] with z hz
    obtain ⟨hw,_,_,r⟩ := hz
    exact ⟨hw,r⟩

end InvariantsUniversality.ShaniFilter
