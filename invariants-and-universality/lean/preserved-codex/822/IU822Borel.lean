import IU822Carrier
import IU822RealizePayoffs

/-!
The Borel domain used in the prescribed-law clause. Separations are on the
internal Cantor carrier and its power set. Closure under unions quantifies
over actual graphs with the structure's least inductive set as domain.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code DiagProb
universe u
variable {M : Type u} [L.Structure M]

theorem zf_cylinder (h : M ⊨ zf) (r n : M) : ∃! A, cylinder A r n := by
  obtain ⟨C, hC⟩ := zf_binaryCarrier h
  have hd : (Set.univ : Set M).Definable₁ L {x | agrees x r n} :=
    parameters (M := M) (n := 2) (k := 1)
      (dagrees (Sum.inr 0 : Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1)) ![r, n]
  obtain ⟨A, hA⟩ := zf_separation h C hd
  have hc : cylinder A r n := fun x => (hA x).trans (and_congr (hC x) Iff.rfl)
  exact ⟨A, hc, fun B hb => zf_extensionality h B A fun x => (hb x).trans (hc x).symm⟩

theorem zf_borel_cylinder (h : M ⊨ zf) {A r n : M}
    (hr : binary r) (hn : nat n) (hc : cylinder A r n) : borel A := by
  refine ⟨fun x hx => ((hc x).mp hx).1, fun D hD => ?_⟩
  obtain ⟨B, hBD, hb⟩ := hD.2.1 r n hr hn
  have e := zf_extensionality h B A fun x => (hb x).trans (hc x).symm
  exact e ▸ hBD

theorem zf_cylinder_clopen (h : M ⊨ zf) {r n : M} (hr : binary r) (hn : nat n) :
    ∃ A, cylinder A r n ∧ mem r A ∧ borel A ∧ openCantor A ∧ closedCantor A := by
  obtain ⟨A, hc, _⟩ := zf_cylinder h r n
  exact ⟨A, hc, (hc r).mpr ⟨hr, agrees_refl r n⟩, zf_borel_cylinder h hr hn hc,
    cylinder_clopen hc hn⟩

theorem zf_borel_complement (h : M ⊨ zf) {A : M} (ha : borel A) :
    ∃ B : M, borel B ∧ ∀ r, mem r B ↔ binary r ∧ ¬ mem r A := by
  obtain ⟨C, hC⟩ := zf_binaryCarrier h
  have hd : (Set.univ : Set M).Definable₁ L {x | ¬ mem x A} :=
    parameters (M := M) (n := 1) (k := 1)
      (dnot (dmem (Sum.inr 0 : Fin 1 ⊕ Fin 1) (.inl 0))) ![A]
  obtain ⟨B, hB⟩ := zf_separation h C hd
  have hc : ∀ r, mem r B ↔ binary r ∧ ¬ mem r A :=
    fun r => (hB r).trans (and_congr (hC r) Iff.rfl)
  refine ⟨B, ⟨fun r hr => ((hc r).mp hr).1, fun D hD => ?_⟩, hc⟩
  obtain ⟨B', hm, hc'⟩ := hD.2.2.1 A (ha.2 D hD)
  have e := zf_extensionality h B' B fun x => (hc' x).trans (hc x).symm
  exact e ▸ hm

theorem zf_borel_union (h : M ⊨ zf) {F Y : M} (hf : sequenceIn F Y)
    (hb : ∀ i A : M, nat i → app F i A → borel A) :
    ∃ B : M, borel B ∧ unionOf F B := by
  obtain ⟨C, hC⟩ := zf_binaryCarrier h
  have hd : (Set.univ : Set M).Definable₁ L {r | inUnion F r} :=
    parameters (M := M) (n := 1) (k := 1)
      (dinUnion (Sum.inl 0 : Fin 1 ⊕ Fin 1) (.inr 0)) ![F]
  obtain ⟨B, hB⟩ := zf_separation h C hd
  have hu : unionOf F B := by
    intro r
    refine (hB r).trans ⟨And.right, fun hyp => ⟨?_, hyp⟩⟩
    obtain ⟨i, A, hi, ha, hr⟩ := hyp
    exact (hC r).mpr ((hb i A hi ha).1 r hr)
  refine ⟨B, ⟨fun r hr => (hC r).mp ((hB r).mp hr).1, fun D hD => ?_⟩, hu⟩
  obtain ⟨w, hw, hg⟩ := hf
  have hFD : sequenceIn F D := by
    refine ⟨w, hw, ?_, hg.2⟩
    intro p hp
    obtain ⟨i, A, hi, _, ha⟩ := hg.1 p hp
    exact ⟨i, A, hi, (hb i A ⟨w, hw, hi⟩ ⟨p, ha, hp⟩).2 D hD, ha⟩
  obtain ⟨B', hm, hu'⟩ := hD.2.2.2 F hFD
  have e := zf_extensionality h B' B fun x => (hu' x).trans (hu x).symm
  exact e ▸ hm

theorem zf_borelFamily (h : M ⊨ zf) : ∃! D : M, borelFamily D := by
  obtain ⟨C, hC⟩ := zf_binaryCarrier h
  obtain ⟨P, hP⟩ := zf_power h C
  have hd : (Set.univ : Set M).Definable₁ L {x | borel x} :=
    parameters (M := M) (n := 0) (k := 1) (dborel (Sum.inr 0 : Fin 0 ⊕ Fin 1)) Fin.elim0
  obtain ⟨D, hD⟩ := zf_separation h P hd
  have hm : ∀ A, mem A D ↔ borel A := fun A =>
    (hD A).trans ⟨And.right, fun ha =>
      ⟨(hP A).mpr (fun x hx => (hC x).mpr (ha.1 x hx)), ha⟩⟩
  refine ⟨D, ⟨⟨fun A ha => ((hm A).mp ha).1, ?_, ?_, ?_⟩, hm⟩,
    fun B hb => zf_extensionality h B D fun A => (hb.2 A).trans (hm A).symm⟩
  · intro r n hr hn
    obtain ⟨A, hc, _⟩ := zf_cylinder h r n
    exact ⟨A, (hm A).mpr (zf_borel_cylinder h hr hn hc), hc⟩
  · intro A ha
    obtain ⟨B, hb, hc⟩ := zf_borel_complement h ((hm A).mp ha)
    exact ⟨B, (hm B).mpr hb, hc⟩
  · intro F hf
    have hb : ∀ i A, nat i → app F i A → borel A := by
      obtain ⟨_, _, hg⟩ := hf
      exact fun _ A _ ha => (hm A).mp (app_typed hg ha).2
    obtain ⟨B, hB, hu⟩ := zf_borel_union h hf hb
    exact ⟨B, (hm B).mpr hB, hu⟩

/- The cylinder at the empty history really is the full internal Cantor
space. Its center can be chosen as the internally constant zero sequence. -/
theorem zf_zeroBinary (h : M ⊨ zf) {o : M} (ho : zero o) :
    ∃ r, binary r ∧ ∀ i, nat i → app r i o := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨t, ht⟩ := zf_isTwo h
  have hd : (Set.univ : Set M).Definable₂ L {p | orderedPair p.2 p.1 o} :=
    parameters (M := M) (n := 1) (k := 2)
      (dorderedPair (Sum.inr 1 : Fin 1 ⊕ Fin 2) (.inr 0) (.inl 0)) ![o]
  obtain ⟨r, hr⟩ := zf_replacement h w hd (by
    intro i _
    obtain ⟨p, hp⟩ := zf_orderedPair h i o
    exact ⟨p, hp, fun q hq => zf_orderedPair_unique h hq hp⟩)
  have ha : ∀ i, mem i w → app r i o := by
    intro i hi
    obtain ⟨p, hp⟩ := zf_orderedPair h i o
    exact ⟨p, hp, (hr p).mpr ⟨i, hi, hp⟩⟩
  refine ⟨r, ⟨w, t, hw, ht, ?_, ?_⟩, fun i hi => ha i ((hw.mem_iff i).mpr hi)⟩
  · intro p hp
    obtain ⟨i, hi, hk⟩ := (hr p).mp hp
    exact ⟨i, o, hi, (ht o).mpr (.inl ho), hk⟩
  · intro i hi
    refine ⟨o, ha i hi, ?_⟩
    rintro y ⟨p, hiy, hp⟩
    obtain ⟨_, _, hk⟩ := (hr p).mp hp
    exact (orderedPair_inj hiy hk).2

theorem cylinder_zero_iff {C r o : M} (ho : zero o) :
    cylinder C r o ↔ ∀ x, mem x C ↔ binary x := by
  have ha : ∀ x, agrees x r o := fun _ i hi => (ho i hi).elim
  exact ⟨fun hc x => (hc x).trans ⟨And.left, fun hx => ⟨hx, ha x⟩⟩,
    fun hc x => (hc x).trans ⟨fun hx => ⟨hx, ha x⟩, And.left⟩⟩

theorem zf_borel_full (h : M ⊨ zf) {C : M} (hc : ∀ x, mem x C ↔ binary x) :
    borel C := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨o, ho, how⟩ := hw.1.1
  obtain ⟨r, hr, _⟩ := zf_zeroBinary h ho
  exact zf_borel_cylinder h hr ⟨w, hw, how⟩ ((cylinder_zero_iff ho).mpr hc)

theorem zf_borel_empty (h : M ⊨ zf) {o : M} (ho : zero o) : borel o := by
  obtain ⟨C, hC⟩ := zf_binaryCarrier h
  obtain ⟨B, hb, hc⟩ := zf_borel_complement h (zf_borel_full h hC)
  have hz : zero B := fun r hr => ((hc r).mp hr).2 ((hC r).mpr ((hc r).mp hr).1)
  exact zf_zero_unique h hz ho ▸ hb

theorem zf_cylinder_realize (h : M ⊨ zf) :
    ∃ φ : L.Formula (Fin 3),
      (∀ A r n : M, φ.Realize ![A,r,n] ↔ cylinder A r n) ∧
      ∀ r n : M, ∃! A : M, φ.Realize ![A,r,n] := by
  obtain ⟨φ, hφ⟩ := dcylinder (M := M) (0 : Fin 3) 1 2
  have he : ∀ A r n : M, φ.Realize ![A,r,n] ↔ cylinder A r n :=
    fun A r n => hφ ![A,r,n]
  exact ⟨φ, he, fun r n => (existsUnique_congr (fun A => he A r n)).mpr (zf_cylinder h r n)⟩

theorem zf_borelFamily_realize (h : M ⊨ zf) :
    ∃ φ : L.Formula (Fin 1), (∀ D : M, φ.Realize ![D] ↔ borelFamily D) ∧
      ∃! D : M, φ.Realize ![D] := by
  obtain ⟨φ, hφ⟩ := dborelFamily (M := M) (0 : Fin 1)
  have he : ∀ D : M, φ.Realize ![D] ↔ borelFamily D := fun D => hφ ![D]
  exact ⟨φ, he, (existsUnique_congr he).mpr (zf_borelFamily h)⟩

end IU822Internal
