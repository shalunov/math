import IU892DSplitCylinders

/-! An internal cylinder times a Borel set belongs to every square
sigma algebra. For countable unions the sequence of products is itself
a graph in the model. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000

open FirstOrder Language
namespace IU.SmallTests.DMeasure
universe u
variable {M : Type u} [L.Structure M]
variable {w c t A B P h S : M}

theorem sigma_relative {U V E : M} (Z : ZF M) (hs : SigmaIn S h w)
    (hu : U ∈ₘ S) (hv : V ∈ₘ S) (he : DiffSet E U V) : E ∈ₘ S := by
  obtain ⟨d,hd⟩ := Z.diff h U
  obtain ⟨j,hj⟩ := Z.join d V
  refine hs.2.2.1 j E (hs.2.2.2.1 d V j (hs.2.2.1 U d hu hd) hv hj) ?_
  intro x
  rw [he x,hj x,hd x]
  constructor
  · rintro ⟨hxu,hxv⟩
    exact ⟨hs.1 U hu x hxu,fun g => g.elim (fun k => k.2 hxu) hxv⟩
  · rintro ⟨hxh,g⟩
    exact ⟨Classical.byContradiction fun k => g (.inl ⟨hxh,k⟩),fun k => g (.inr k)⟩

theorem cylinder_times_borel (Z : ZF M) (hw : Omega w) (hs : SquareSigma S h c w)
    (ht : Word t w) (hA : Cylinder A t c) (hB : BorelSet B c w)
    (hP : ProductOf P A B) : P ∈ₘ S := by
  obtain ⟨v,hv⟩ := Z.power c
  obtain ⟨r,hr⟩ := Z.cut v (fun e => ∃ p, ProductOf p (e (param A)) (e arg) ∧ p ∈ₘ e (param S))
    (by apply D.ex; apply D.conj; apply D.ProductOf; apply D.atom)
  have test (b : M) : b ∈ₘ r ↔ Sub b c ∧ ∃ p, ProductOf p A b ∧ p ∈ₘ S :=
    (hr b).trans (and_congr (hv b) Iff.rfl)
  have base (b s : M) (hs' : Word s w) (hb : Cylinder b s c) :
      ∃ p, ProductOf p A b ∧ p ∈ₘ S := by
    obtain ⟨p,hp⟩ := Z.product A b
    exact ⟨p,hp,hs.2 A b p t s ht hs' hA hb hp⟩
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨b,hb⟩ := Z.bin
  obtain ⟨p₀,hp₀,hpS⟩ := base c z ⟨b,z,hb,hzw,hz.map b⟩
    (fun x => ⟨fun e => ⟨e,fun i hi => (hz i hi).elim⟩,And.left⟩)
  have sigma : BaseSigma r c w := by
    refine ⟨⟨fun b hbr => ((test b).mp hbr).1,
      (test c).mpr ⟨fun _ e => e,p₀,hp₀,hpS⟩,?_,?_,?_⟩,
      fun y s hsw hy => (test y).mpr ⟨fun x hx => ((hy x).mp hx).1,base y s hsw hy⟩⟩
    · intro y d hy hd
      obtain ⟨_,p,hp,hps⟩ := (test y).mp hy
      obtain ⟨q,hq⟩ := Z.product A d
      refine (test d).mpr ⟨fun x hx => ((hd x).mp hx).1,q,hq,
        sigma_relative Z hs.1 hpS hps ?_⟩
      intro u
      constructor
      · intro hqu
        obtain ⟨x,l,hx,hl,eq⟩ := (hq u).mp hqu
        obtain ⟨hlc,hn⟩ := (hd l).mp hl
        exact ⟨hp₀.get hx hlc eq,fun hpu => hn ((hp.read Z).mp ((eq.read Z p).mpr hpu)).2⟩
      · rintro ⟨hpu,hn⟩
        obtain ⟨x,l,hx,hl,eq⟩ := (hp₀ u).mp hpu
        exact hq.get hx ((hd l).mpr ⟨hl,fun e => hn (hp.get hx e eq)⟩) eq
    · intro y d j hy hd hj
      obtain ⟨hyc,p,hp,hps⟩ := (test y).mp hy
      obtain ⟨hdc,q,hq,hqs⟩ := (test d).mp hd
      obtain ⟨l,hl⟩ := Z.product A j
      refine (test j).mpr ⟨fun x hx => ((hj x).mp hx).elim (hyc x) (hdc x),l,hl,
        hs.1.2.2.2.1 p q l hps hqs ?_⟩
      intro u
      constructor
      · intro hm
        obtain ⟨x,y',hx,hy',eq⟩ := (hl u).mp hm
        exact ((hj y').mp hy').imp (fun e => hp.get hx e eq) (fun e => hq.get hx e eq)
      · rintro (hm|hm)
        · obtain ⟨x,y',hx,hy',eq⟩ := (hp u).mp hm
          exact hl.get hx ((hj y').mpr (.inl hy')) eq
        · obtain ⟨x,y',hx,hy',eq⟩ := (hq u).mp hm
          exact hl.get hx ((hj y').mpr (.inr hy')) eq
    · intro f d hf hd
      obtain ⟨g,hg,he⟩ := Z.makeMap w S (fun e =>
        ∃ y, Get (e (par f)) (e fstV) y ∧ ProductOf (e sndV) (e (par A)) y)
        (by apply D.ex; apply D.conj; apply D.Get; apply D.ProductOf) (by
          intro i hi
          obtain ⟨y,hy⟩ := hf.total hi
          obtain ⟨_,q,hq,hqs⟩ := (test y).mp (hf.range hy)
          refine ⟨q,⟨hqs,y,hy,hq⟩,?_⟩
          rintro q' ⟨_,y',hy',hq'⟩
          have eq : y' = y := hf.single hy' hy
          subst y'
          exact Z.ext fun x => (hq' x).trans (hq x).symm)
      change ∀ i q, Get g i q → ∃ y, Get f i y ∧ ProductOf q A y at he
      obtain ⟨l,hl⟩ := Z.product A d
      refine (test d).mpr ⟨?_,l,hl,hs.1.2.2.2.2 g l hg ?_⟩
      · intro x hx
        obtain ⟨_,y,_,hy,hxy⟩ := (hd x).mp hx
        exact ((test y).mp (hf.range hy)).1 x hxy
      · intro u
        constructor
        · intro hm
          obtain ⟨x,m,hx,hm',eq⟩ := (hl u).mp hm
          obtain ⟨i,y,hi,hy,hmy⟩ := (hd m).mp hm'
          obtain ⟨q,hq⟩ := hg.total hi
          obtain ⟨y',hy',hp⟩ := he i q hq
          have ey := hf.single hy' hy
          subst y'
          exact ⟨i,q,hi,hq,hp.get hx hmy eq⟩
        · rintro ⟨i,q,hi,hq,hqu⟩
          obtain ⟨y,hy,hp⟩ := he i q hq
          obtain ⟨x,m,hx,hm',eq⟩ := (hp u).mp hqu
          exact hl.get hx ((hd m).mpr ⟨i,y,hi,hy,hm'⟩) eq
  obtain ⟨_,p,hp,hps⟩ := (test B).mp (hB.2 r sigma)
  have eq : p = P := Z.ext fun x => (hp x).trans (hP x).symm
  exact eq ▸ hps

#check cylinder_times_borel
#print axioms sigma_relative
#print axioms cylinder_times_borel
end IU.SmallTests.DMeasure
