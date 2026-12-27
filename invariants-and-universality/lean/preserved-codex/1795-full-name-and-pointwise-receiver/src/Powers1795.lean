import Functions1795

/-! Full power objects and the exact continuum test at an ordinary world. -/
noncomputable section
namespace IU1795.Full
open Cardinal EastonBV EastonBV.Name EastonBV.SetFormula IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Full
universe u
variable {Ω X Y Z I : Type u} {κ θ q : Cardinal.{u}} {w : Ω}
variable {A : Obj Ω}

def bitName (Ω : Type u) (s : Set (Color κ)) : Obj Ω :=
  Power.bits (fun i => { _w : Ω | i ∈ s })

theorem bitAt (s : Set (Color κ)) (i : Color κ) :
    Holds w (checked (Set Ω) i) (bitName Ω s) ↔ i ∈ s := by
  unfold Holds bitName
  rw [Power.mem_bits]
  rfl

theorem bitSubset (w : Ω) (s : Set (Color κ)) :
    w ∈ sub (bitName Ω s) (ord (Set Ω) κ) := by
  unfold bitName IU1794.Extension.ord
  rw [Power.bits_sub]
  trivial

def subsets (w : Ω) (κ : Cardinal.{u}) :
    Code w (Power.name (Set Ω) κ) (Set (Color κ)) where
  put := bitName Ω
  typed s := by
    unfold Holds
    rw [Power.mem_name]
    exact bitSubset w s
  inj := by
    intro s t e
    exact Set.ext fun i => (bitAt (w := w) s i).symm.trans
      (((equalAt _ _).mp e _).trans (bitAt t i))
  cover a ha := by
    unfold Holds at ha
    rw [Power.mem_name,subsetAt] at ha
    let s := {i : Color κ | Holds w (checked (Set Ω) i) a}
    refine ⟨s,(equalAt _ _).mpr fun z => ?_⟩
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := (colors w κ).cover z (ha z hz)
      exact Holds.move ((bitAt s i).mpr (hz.move hi (.refl _))) hi.symm (.refl _)
    · intro hz
      obtain ⟨i,hi⟩ := (colors w κ).cover z ((subsetAt _ _).mp (bitSubset w s) z hz)
      exact Holds.move (show Holds w (checked (Set Ω) i) a from
        (bitAt s i).mp (hz.move hi (.refl _))) hi.symm (.refl _)

abbrev Bits := Set (Color (ℵ₀ : Cardinal.{u}))
abbrev bitsCode (w : Ω) : Code w (Cantor (Set Ω)) Bits.{u} := subsets w ℵ₀

theorem bitsCard : #Bits.{u} = 𝔠 := by rw [Bits,mk_set,mk_ord_toType,two_power_aleph0]

theorem bijAt (r : Code w A X) (q : Cardinal.{u}) :
    w ∈ (⨆ f : Color q → Obj Ω, bij A f) ↔ q = #X := by
  simp only [supAt,bij,meetAt,infAt,Set.mem_himp_iff]
  constructor
  · rintro ⟨f,hf,inj,surj⟩
    choose g hg using fun i => r.cover (f i) (hf i)
    have hi : Function.Injective g := by
      intro i j e
      have he := hg i
      rw [e] at he
      exact (colors w q).inj (inj i j (he.trans (hg j).symm))
    have hs : Function.Surjective g := by
      intro x
      obtain ⟨i,he⟩ := surj (r.put x) (r.typed x)
      exact ⟨i,(r.inj (EqAt.trans he (hg i))).symm⟩
    exact (mk_ord_toType q).symm.trans (Cardinal.eq.mpr ⟨Equiv.ofBijective g ⟨hi,hs⟩⟩)
  · intro h
    obtain ⟨e⟩ : Nonempty (Color q ≃ X) := Cardinal.eq.mp ((mk_ord_toType q).trans h)
    refine ⟨fun i => r.put (e i),fun i => r.typed _,fun i j h' => ?_,fun y hy => ?_⟩
    · obtain rfl := e.injective (r.inj h')
      exact EqAt.refl _
    · obtain ⟨x,hx⟩ := r.cover _ hy
      obtain ⟨i,rfl⟩ := e.surjective x
      exact ⟨i,hx⟩

theorem continuumAt (w : Ω) (κ : Cardinal.{u}) :
    w ∈ continuum (Set Ω) κ ↔ κ = 𝔠 :=
  (bijAt (bitsCode w) κ).trans (by rw [bitsCard])

theorem powerAt (w : Ω) (κ q : Cardinal.{u}) :
    w ∈ (⨆ f : Color q → Obj Ω, bij (Power.name (Set Ω) κ) f) ↔ q = 2 ^ κ :=
  (bijAt (subsets w κ) q).trans (by rw [mk_set,mk_ord_toType])

end IU1795.Full
