import RelayProjectedTypeNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {I Codes L S a : V.obj}

/-- Neeman 3.22 uses a single set coding all the actual marked types
on its increasing languages. With the actual formulas coded as elements
of one stock Codes, this constructs both the type table and the set
H of the internal pairs (code, rank/language index). -/
theorem actual_rank_type_bank (langs : V.Map L I (V.power Codes))
    {P : V.obj} (pairs : V.Product Codes I P) :
    ∃ B H, V.Map B I (V.power Codes) ∧ V.sub H P ∧
      (∀ i, V.mem i I → typeTruth V (V.app L i) S a (V.app B i)) ∧
      (∀ c i, V.mem (V.ordered c i) H ↔
        V.mem i I ∧ V.mem c (V.app L i) ∧ V.mem (V.ordered c a) S) := by
  obtain ⟨B,b⟩ := V.relate I (V.power Codes) (push L (push S (V.env a)))
    (fun q => ∃ C, V.atPair (q 2) (q 0) C ∧ typeTruth V C (q 3) (q 4) (q 1))
    (by unfold typeTruth; sets16410)
  change V.Rel I (V.power Codes) B (fun i T =>
    ∃ C, V.atPair L i C ∧ typeTruth V C S a T) at b
  have dsubset i (hi : V.mem i I) :
      V.sub (V.app L i) Codes := (V.laws.power_spec _ _).mp (langs.2 _ hi).1
  obtain ⟨mb,bb⟩ := b.map (by
    intro i hi
    obtain ⟨T, ht⟩ := actual_type_section V (V.app L i) S a
    have sb : V.sub T Codes := fun c hc => dsubset i hi c ((ht c).mp hc).1
    refine ⟨T,(V.laws.power_spec _ _).mpr sb,⟨_,(langs.2 _ hi).2,ht⟩,?_⟩
    rintro T' _ ⟨C,lc,ht'⟩
    have le := map_at langs lc
    subst C
    exact type_section_unique ht' ht)
  have types i (hi : V.mem i I) :
      typeTruth V (V.app L i) S a (V.app B i) := by
    obtain ⟨C,lc,tt⟩ := bb i hi
    have le := map_at langs lc
    subst C
    exact tt
  obtain ⟨H,h⟩ := V.cut P (V.env B) (fun q =>
    ∃ c i T, q 0 = V.ordered c i ∧ V.atPair (q 1) i T ∧ V.mem c T) (by sets16410)
  change ∀ p, V.mem p H ↔ V.mem p P ∧
    ∃ c i T, p = V.ordered c i ∧ V.atPair B i T ∧ V.mem c T at h
  refine ⟨B,H,mb,fun p ph => ((h p).mp ph).1,types,?_⟩
  intro c i
  constructor
  · intro hci
    obtain ⟨_,c',i',T,eq,bi,ct⟩ := (h _).mp hci
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    have hi := (pair_domain mb bi).1
    have te := map_at mb bi
    subst T
    exact ⟨hi,(types i hi c).mp ct⟩
  · rintro ⟨hi,cc,cs⟩
    have ht := (types i hi c).mpr ⟨cc,cs⟩
    exact (h _).mpr ⟨(pairs _).mpr ⟨c,i,dsubset i hi c cc,hi,rfl⟩,
      c,i,_,rfl,(mb.2 _ hi).2,ht⟩

end IU13B2.Dyadic.InternalTree.Loom
