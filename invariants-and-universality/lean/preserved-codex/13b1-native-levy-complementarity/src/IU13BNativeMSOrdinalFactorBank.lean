import IU13BNativeMSOrdinalFactorRecord

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B1.Large
variable {M : ZFCModel.{0}}

def NativeFactorArguments (M : ZFCModel.{0}) (p B T T' L L' r : M.obj) : Prop :=
  ∃ a b c d, p = M.ordered B a ∧ a = M.ordered T b ∧ b = M.ordered T' c ∧
    c = M.ordered L d ∧ d = M.ordered L' r

theorem native_factor_arguments_unique {p B T T' L L' r C S S' K K' q : M.obj}
    (x : NativeFactorArguments M p B T T' L L' r)
    (y : NativeFactorArguments M p C S S' K K' q) :
    B = C ∧ T = S ∧ T' = S' ∧ L = K ∧ L' = K' ∧ r = q := by
  obtain ⟨_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩ := x
  obtain ⟨_,_,_,_,h₀,rfl,rfl,rfl,rfl⟩ := y
  obtain ⟨h₁,t⟩ := ordered_inj (M := M) h₀
  obtain ⟨h₂,t⟩ := ordered_inj (M := M) t
  obtain ⟨h₃,t⟩ := ordered_inj (M := M) t
  obtain ⟨h₄,t⟩ := ordered_inj (M := M) t
  obtain ⟨h₅,h₆⟩ := ordered_inj (M := M) t
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

def NativeIndexedOrdinalFactor (M : ZFCModel.{0}) (c J : M.obj) : Prop :=
  ∃ B T T' L L' p, NativeFactorArguments M c B T T' L L' p ∧
    NativeOrdinalFactorRecord M B T T' L L' p J

theorem native_indexed_ordinal_factor_definable (M : ZFCModel.{0}) (c j : Nat) :
    M.D (fun s => NativeIndexedOrdinalFactor M (s c) (s j)) := by
  unfold NativeIndexedOrdinalFactor NativeFactorArguments NativeOrdinalFactorRecord PullFunction
  sets16410

/-- The exact old indexed edge argument. It contains the original
projection and the two canonical presentations, not any factor map. -/
def NativeOrdinalFactorAvailable (M : ZFCModel.{0}) (α c : M.obj) : Prop :=
  ∃ B B' U U' F F' T T' L L' p,
    NativeFactorArguments M c B' T T' L L' p ∧
    OrdPowerPresentation M B U α F T L ∧ OrdPowerPresentation M B' U' α F' T' L' ∧
    M.Map p B' B ∧ MeasuresBy M B' B U' U p ∧
    PowerFilter M B U ∧ PowerFilter M B' U' ∧
    (∀ X, M.mem X U → M.sub X B) ∧ (∀ X, M.mem X U' → M.sub X B')

theorem native_indexed_ordinal_factor_exists_unique {α c : M.obj}
    (arg : NativeOrdinalFactorAvailable M α c) :
    ∃ J, NativeIndexedOrdinalFactor M c J ∧
      ∀ J', NativeIndexedOrdinalFactor M c J' → J' = J := by
  obtain ⟨B,B',U,U',F,F',T,T',L,L',p,d,a,b,pm,h,u,v,s,t⟩ := arg
  obtain ⟨J,j⟩ := native_ordinal_factor_record_actual a b pm h u v s t
  refine ⟨J,⟨B',T,T',L,L',p,d,j⟩,?_⟩
  rintro J' ⟨X,Y,Y',H,H',r,e,j'⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := native_factor_arguments_unique d e
  exact native_ordinal_factor_record_unique a b pm j' j

/-- Actual Replacement over all old prepared projection edges produces
their single internally coded factor map family. No edge gains a
factor by external or parameter-by-parameter choice. -/
theorem native_ordinal_factor_bank {α I C V : M.obj} (cm : M.Map C I V)
    (rows : ∀ i, M.mem i I → NativeOrdinalFactorAvailable M α (M.app C i)) :
    ∃ Stock J, M.Map J I Stock ∧ ∀ i, M.mem i I →
      NativeIndexedOrdinalFactor M (M.app C i) (M.app J i) := by
  let P (s : Nat → M.obj) :=
    ∃ c, M.atPair (s 2) (s 1) c ∧ NativeIndexedOrdinalFactor M c (s 0)
  obtain ⟨φ,hφ⟩ : M.D P := by
    unfold P
    exact D.some ((D.atPair M 3 2 0).both (native_indexed_ordinal_factor_definable M 0 1))
  have exactp i j (ii : M.mem i I) :
      φ.holds M.mem (push j (push i (M.env C))) ↔ NativeIndexedOrdinalFactor M (M.app C i) j := by
    refine (hφ _).trans ?_
    change (∃ z, M.atPair C i z ∧ NativeIndexedOrdinalFactor M z j) ↔ _
    exact ⟨fun ⟨z,zi,r⟩ => (map_at cm zi).symm ▸ r,fun r => ⟨_,(cm.2 _ ii).2,r⟩⟩
  obtain ⟨Stock,stock⟩ := M.laws.replacement φ (M.env C) I (by
    intro i ii
    obtain ⟨j,jv,u⟩ := native_indexed_ordinal_factor_exists_unique (rows _ ii)
    exact ⟨j,(exactp i j ii).mpr jv,fun j' jv' => u _ ((exactp i j' ii).mp jv')⟩)
  obtain ⟨J,r⟩ := M.relate I Stock (M.env C)
    (fun s => ∃ c, M.atPair (s 2) (s 0) c ∧ NativeIndexedOrdinalFactor M c (s 1))
    (by
      change M.D (fun s => ∃ c, M.atPair (s 5) (s 0) c ∧ NativeIndexedOrdinalFactor M c (s 1))
      exact D.some ((D.atPair M 6 1 0).both (native_indexed_ordinal_factor_definable M 0 2)))
  change M.Rel I Stock J (fun i j => ∃ c, M.atPair C i c ∧ NativeIndexedOrdinalFactor M c j) at r
  obtain ⟨jm,jr⟩ := r.map (by
    intro i ii
    obtain ⟨j,jv,u⟩ := native_indexed_ordinal_factor_exists_unique (rows _ ii)
    refine ⟨j,(stock _).mpr ⟨i,ii,(exactp i j ii).mpr jv⟩,⟨_,(cm.2 _ ii).2,jv⟩,?_⟩
    rintro j' _ ⟨z,zi,q⟩
    exact u _ ((map_at cm zi).symm ▸ q))
  refine ⟨Stock,J,jm,fun i ii => ?_⟩
  obtain ⟨z,zi,j⟩ := jr _ ii
  exact (map_at cm zi).symm ▸ j

end IU13B1.Large
