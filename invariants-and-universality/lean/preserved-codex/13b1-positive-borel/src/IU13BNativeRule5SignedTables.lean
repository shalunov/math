import IU13BNativeRule5SignedDefs

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/- Exact rank-language and truth-table constructions from
IU13BNativeOrdinaryLanguages, RelayMarkedTypeNative and
RelayRankTypeBankNative in the same local namespace. -/
private theorem native_ordinary_lang_value (V : ZFCModel.{0}) (Pack Base i : V.obj) :
    ∃ S, ∀ p, V.mem p S ↔ V.mem p Pack ∧ ordinaryFrozenLanguagePair V Base i p := by
  obtain ⟨S,s⟩ := V.cut Pack (push Base (V.env i))
    (fun s => ordinaryFrozenLanguagePair V (s 1) (s 2) (s 0))
    (by unfold ordinaryFrozenLanguagePair; sets16410)
  exact ⟨S,s⟩

/-- Build all rank languages as one actual internal map, with no
supplied language family or selected external enumeration. -/
theorem native_ordinary_rank_languages {I W T Pack : V.obj}
    (rank : V.Map W I T) :
    ∃ Lang, V.Map Lang I (V.power Pack) ∧
      ∀ i, V.mem i I → ∀ p, V.mem p (V.app Lang i) ↔
        V.mem p Pack ∧ ordinaryFrozenLanguagePair V (V.app W i) i p := by
  obtain ⟨Lang,l⟩ := V.relate I (V.power Pack) (push W (V.env Pack))
    (fun s => ∃ R, V.atPair (s 2) (s 0) R ∧
      ∀ p, V.mem p (s 1) ↔ V.mem p (s 3) ∧ ordinaryFrozenLanguagePair V R (s 0) p)
    (by unfold ordinaryFrozenLanguagePair; sets16410)
  change V.Rel I (V.power Pack) Lang (fun i S => ∃ R, V.atPair W i R ∧
    ∀ p, V.mem p S ↔ V.mem p Pack ∧ ordinaryFrozenLanguagePair V R i p) at l
  obtain ⟨lm,read⟩ := l.map (by
    intro i hi
    obtain ⟨S,s⟩ := native_ordinary_lang_value V Pack (V.app W i) i
    have sub : V.sub S Pack := fun p hp => ((s _).mp hp).1
    refine ⟨S,(V.laws.power_spec _ _).mpr sub,⟨_,(rank.2 _ hi).2,s⟩,?_⟩
    rintro S' _ ⟨R,re,e⟩
    have eq := map_at rank re
    subst R
    exact V.laws.ext _ _ (fun p => (e p).trans (s p).symm))
  refine ⟨Lang,lm,?_⟩
  intro i hi p
  obtain ⟨R,re,s⟩ := read i hi
  have eq := map_at rank re
  subst R
  exact s p

variable {C S a T : V.obj}

theorem actual_type_section (V : ZFCModel.{0}) (C S a : V.obj) :
    ∃ T, typeTruth V C S a T := by
  obtain ⟨T,d⟩ := V.cut C (push a (V.env S))
    (fun s => ∃ z, z = V.ordered (s 0) (s 1) ∧ V.mem z (s 2)) (by sets16410)
  exact ⟨T,fun c => (d _).trans (and_congr Iff.rfl
    ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩)⟩

theorem type_section_unique {C S a T T' : V.obj}
    (h : typeTruth V C S a T) (k : typeTruth V C S a T') : T = T' :=
  V.laws.ext _ _ (fun c => (h c).trans (k c).symm)

variable {I Codes L : V.obj}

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

end IU13B1.RankClock.Rule5
