import Sizes1795

/-! Read the donor's exact run and row formulas on unrestricted names.
The label witness precedes the quantifier over all tuples. -/
noncomputable section
namespace IU1795.Full
open Cardinal EastonBV EastonBV.Name EastonBV.SetFormula IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Full
universe u
variable {Ω X Y Z I : Type u} {κ θ q : Cardinal.{u}} {w : Ω}

abbrev Rule (κ : Cardinal.{u}) (I : Type u) := (I → Color κ) → Bits.{u}
abbrev arguments (w : Ω) (I : Type u) (κ : Cardinal.{u}) :
    Code w (inputs (Set Ω) I κ) (I → Color κ) :=
  (codes w I).arrow (colors w κ)

abbrev rules (w : Ω) (I : Type u) (κ : Cardinal.{u}) :
    Code w (decoders (Set Ω) I κ) (Rule κ I) :=
  (arguments w I κ).arrow (bitsCode w)

variable [Nontrivial I] (X : I → Type u)
abbrev faces (w : Ω) (κ : Cardinal.{u}) :
    Code w (labels (Set Ω) X κ) (TaggedFace X → Color κ) :=
  (codes w (TaggedFace X)).arrow (colors w κ)

abbrev sheets (w : Ω) : Code w (tables (Set Ω) X) (sites X → Bits.{u}) :=
  (codes w (sites X)).arrow (bitsCode w)

variable {D F A J W : Obj Ω}

theorem runAt {d : Rule κ I} {a : sites X → Bits} {f : TaggedFace X → Color κ}
    (hd : EqAt w D ((rules w I κ).put d)) (ha : EqAt w A ((sheets X w).put a))
    (hf : EqAt w F ((faces X w κ).put f)) :
    w ∈ run X κ D A F ↔ ∀ x, d (fun i => f (tag X x i)) = a (coord X x) := by
  simp only [run,infAt,someAt,meetAt]
  constructor
  · intro h x
    obtain ⟨t,ht,y,hy,out,slots,edge⟩ := h x
    obtain ⟨u,hu⟩ := (arguments w I κ).cover t ht
    obtain ⟨b,hb⟩ := (bitsCode w).cover y hy
    have htup : (fun i => f (tag X x i)) = u := by
      funext i
      obtain ⟨v,hv,ef,et⟩ := slots i
      obtain ⟨l,hl⟩ := (colors w κ).cover _ hv
      have eq := ((codes w (TaggedFace X)).read (colors w κ) hf
        (.refl ((codes w _).put (tag X x i))) hl).mp ef
      exact eq.trans (((codes w I).read (colors w κ) hu
        (.refl ((codes w _).put i)) hl).mp et).symm
    rw [htup]
    exact (((arguments w I κ).read (bitsCode w) hd hu hb).mp edge).trans
      (((codes w (sites X)).read (bitsCode w) ha
        (.refl ((codes w _).put (coord X x))) hb).mp out).symm
  · intro h x
    let u := fun i => f (tag X x i)
    refine ⟨_,(arguments w I κ).typed u,_,(bitsCode w).typed (a (coord X x)),?_,?_,?_⟩
    · exact ((codes w (sites X)).applyAt (bitsCode w) a (coord X x)).move
        (.refl _) (.refl _) ha.symm
    · intro i
      exact ⟨_,(colors w κ).typed (u i),
        ((codes w (TaggedFace X)).applyAt (colors w κ) f (tag X x i)).move
          (.refl _) (.refl _) hf.symm,
        (codes w I).applyAt (colors w κ) u i⟩
    · exact ((arguments w I κ).read (bitsCode w) hd
        (.refl ((arguments w I κ).put u)) (.refl ((bitsCode w).put (a (coord X x))))).mpr (h x)

theorem rowAt (r : Code w J Y) {d : Y → Rule κ I} {a : sites X → Bits}
    (hw : EqAt w W ((r.arrow (rules w I κ)).put d))
    (ha : EqAt w A ((sheets X w).put a)) :
    w ∈ row X κ J W A ↔ ∃ j, ReadsFaces X κ (d j) (fun x => a (coord X x)) := by
  simp only [row,someAt,meetAt]
  constructor
  · rintro ⟨i,hi,D,hD,edge,F,hF,read⟩
    obtain ⟨j,hj⟩ := r.cover i hi
    obtain ⟨b,hb⟩ := (rules w I κ).cover D hD
    obtain ⟨f,hf⟩ := (faces X w κ).cover F hF
    have he := (r.read (rules w I κ) hw hj hb).mp edge
    exact ⟨j,f,(runAt X (he.symm ▸ hb : EqAt w D ((rules w I κ).put (d j))) ha hf).mp read⟩
  · rintro ⟨j,f,read⟩
    exact ⟨_,r.typed j,_,(rules w I κ).typed (d j),
      (r.applyAt (rules w I κ) d j).move (.refl _) (.refl _) hw.symm,
      _,(faces X w κ).typed f,(runAt X (.refl _) ha (.refl _)).mpr read⟩

end IU1795.Full
