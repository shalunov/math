import IU892DKoenigFinite

/-! A single depth separates every pair in a model-finite injective
family of reals. The two bounds on distinguishing coordinates are
taken by formula induction on the model's omega. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

open FirstOrder Language
namespace IU.SmallTests.Growth
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c m f : M}

/-- A definable total relation on a finite ordinal has witnesses
bounded by one internal natural, without a choice of witnesses. -/
theorem finite_bound (Z : ZF M) (hw : Omega w) (hm : m ∈ₘ w)
    (P : Env2 M → Prop) (hP : D P)
    (h : ∀ i, i ∈ₘ m → ∃ n, n ∈ₘ w ∧ P (put i n)) :
    ∃ k, k ∈ₘ w ∧ ∀ i, i ∈ₘ m → ∃ n, n ∈ₘ k ∧ P (put i n) := by
  obtain ⟨p,hp⟩ := Z.product m w
  obtain ⟨r,_,hr⟩ := Z.relation hp P hP
  have existsB : ∀ j, j ∈ₘ w → Sub j m →
      ∃ k, k ∈ₘ w ∧ ∀ i, i ∈ₘ j → ∃ n, n ∈ₘ k ∧ Get r i n := by
    refine hw.induct Z (fun e => Sub (e arg) (e (param m)) →
      ∃ k, k ∈ₘ e (param w) ∧ ∀ i, i ∈ₘ e arg → ∃ n, n ∈ₘ k ∧ Get (e (param r)) i n)
      ?_ ?_ ?_
    · apply D.imp; apply D.sub; apply D.ex; apply D.conj; apply D.atom
      apply D.all; apply D.imp; apply D.atom; apply D.ex; apply D.conj; apply D.atom; apply D.Get
    · intro z hz _
      exact ⟨m,hm,fun i hi => (hz i hi).elim⟩
    · intro j t _ ht ih htm
      obtain ⟨k,hk,hk'⟩ := ih (BM.sub_trans (BM.succ_le ht) htm)
      have hjm : j ∈ₘ m := htm j (BM.succ_hit ht)
      obtain ⟨n,hn,hn'⟩ := h j hjm
      obtain ⟨l,hl,hkl,hnl⟩ := Koenig.above_two Z hw hk hn
      refine ⟨l,hl,fun i hi => ?_⟩
      rcases (ht i).mp hi with hij | e
      · obtain ⟨d,hd,g⟩ := hk' i hij
        exact ⟨d,hw.transitive Z hl k hkl d hd,g⟩
      · subst i
        exact ⟨n,hnl,(hr j n).mpr ⟨hjm,hn,hn'⟩⟩
  obtain ⟨k,hk,he⟩ := existsB m hm (BM.sub_refl m)
  refine ⟨k,hk,fun i hi => ?_⟩
  obtain ⟨n,hn,g⟩ := he i hi
  exact ⟨n,hn,((hr i n).mp g).2.2⟩

def Distinguish (f i j n : M) : Prop :=
  ∀ x y, Get f i x → Get f j y → SameAt x y n → i = j

theorem distinguishD (f i j n : α) :
    D fun e : α → M => Distinguish (e f) (e i) (e j) (e n) := by
  unfold Distinguish
  apply D.all; apply D.all; apply D.imp; apply D.Get; apply D.imp; apply D.Get
  apply D.imp; apply D.SameAt; apply D.eq

theorem separate (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : m ∈ₘ w) (hf : MapTo f m c) (hinj : InjectiveOn f) :
    ∃ n, n ∈ₘ w ∧ ∀ k, k ∈ₘ w → n ∈ₘ k → ∀ i j x y s,
      Get f i x → Get f j y → Graph s k → Sub s x → Sub s y → i = j := by
  obtain ⟨_,_,hc⟩ := hc
  have point (i j : M) (hi : i ∈ₘ m) (hj : j ∈ₘ m) :
      ∃ d, d ∈ₘ w ∧ Distinguish f i j d := by
    by_cases eq : i = j
    · exact ⟨m,hm,fun _ _ _ _ _ => eq⟩
    obtain ⟨x,hx⟩ := hf.total hi
    obtain ⟨y,hy⟩ := hf.total hj
    have hx' := (hc x).mp (hf.range hx)
    have hy' := (hc y).mp (hf.range hy)
    have diff : ∃ d, d ∈ₘ w ∧ ¬ SameAt x y d := by
      by_contra hn
      have e : x = y := Z.mapExt hx'.1 hy'.1
        (fun d hd => Classical.byContradiction fun h => hn ⟨d,hd,h⟩)
      exact eq (hinj i j y (e ▸ hx) hy)
    obtain ⟨d,hd,he⟩ := diff
    refine ⟨d,hd,?_⟩
    intro x' y' hx₁ hy₁ h
    have ex := hf.single hx₁ hx
    have ey := hf.single hy₁ hy
    subst x' y'
    exact (he h).elim
  have row (i : M) (hi : i ∈ₘ m) :
      ∃ l, l ∈ₘ w ∧ ∀ j, j ∈ₘ m → ∃ d, d ∈ₘ l ∧ Distinguish f i j d :=
    finite_bound Z hw hm (fun e => Distinguish (e (par f)) (e (par i)) (e fstV) (e sndV))
      (by apply distinguishD) (fun j hj => point i j hi hj)
  have bound : ∃ n, n ∈ₘ w ∧ ∀ i, i ∈ₘ m → ∃ l, l ∈ₘ n ∧
      ∀ j, j ∈ₘ m → ∃ d, d ∈ₘ l ∧ Distinguish f i j d :=
    finite_bound Z hw hm (fun e => ∀ j, j ∈ₘ e (par m) → ∃ d, d ∈ₘ e sndV ∧
      Distinguish (e (par f)) (e fstV) j d)
      (by apply D.all; apply D.imp; apply D.atom; apply D.ex; apply D.conj
          apply D.atom; apply distinguishD) row
  obtain ⟨n,hn,h⟩ := bound
  refine ⟨n,hn,?_⟩
  intro k hk hnk i j x y s hx hy hs hsx hsy
  obtain ⟨l,hl,hl'⟩ := h i (hf.1.domain hx)
  obtain ⟨d,hd,hij⟩ := hl' j (hf.1.domain hy)
  have hdk := hw.transitive Z hk n hnk d (hw.transitive Z hn l hl d hd)
  obtain ⟨a,ha⟩ := hs.2.1 d hdk
  apply hij x y hx hy
  intro b t hb ht
  exact (((hc x).mp (hf.range hx)).single hb (BM.sub_read hsx ha)).trans
    (((hc y).mp (hf.range hy)).single (BM.sub_read hsy ha) ht)

#check separate
#print axioms finite_bound
#print axioms distinguishD
#print axioms separate
end IU.SmallTests.Growth
