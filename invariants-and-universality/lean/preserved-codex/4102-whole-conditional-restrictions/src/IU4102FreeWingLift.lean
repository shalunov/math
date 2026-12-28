import IU4102FreeWingPatch
import IU4102FreeCentreNear
import IU4102DiagramTests
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o e N X p k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  f r t D T A B A' Y d : V}
variable {priv₀ local₀ local₂ : Prop}

/-- Patching the two wing rows leaves the original pair compatible at
every rank read by the lower agreement and shared split conditions. -/
theorem CentrePatch.withWing (H : ZF V) (ki : succ k i) (ij : succ i j)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (old : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ A B)
    (off : ∀ l, l ≠ i → l ≠ j → ∀ g, val A l g ↔ val A' l g)
    (bits : ClassBits A' i c₃ p₂) (extra : ExtraBits A' j p₂ q₂ e₂)
    (patch : CentrePatch w a i c₃ c₀ p₂ p₀ q₂ q₀ A' T B Y) :
    TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ A' Y := by
  have pre : RawBelow A A' i :=
    fun l li => off _ (fun eq => noSelfMem H i (eq ▸ li))
      (fun eq => asymm H (succMem ij) (eq ▸ li))
  exact patch.typedPair ki mid
    (fun l lk g => (pre _ ((ki _).mpr (.inl lk)) g).symm.trans (old.1 _ lk g))
    (fun m n sh x => (relReplace (pre _ (succMem ki)) m x).symm.trans (old.2.1 m n sh x))
    bits extra

theorem OpenTypedChart.coverFreeWing (H : ZF V)
    (chart : PhysicalChart w a I z o N X p)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (rp : Representatives w a L W i p₂ r) (tp : Representatives w a L W j e₂ t)
    (fi : FibreInjection w a L W i f)
    (desc : ∀ u m, val f u m ↔ ∃ b, val q₂ u b ∧ val r b m)
    (rd : RawAddressData w a D) (T : V) :
    ∃ s A B, val V₀ s A ∧ val V₁ s B ∧ FreeWing i j c₃ r f t D A ∧ FreeCentre i c₀ p₀ q₀ T B := by
  obtain ⟨A,sa⟩ := total full.graphs.1 wing.common.labels
  obtain ⟨B,sb⟩ := total full.graphs.2 wing.common.labels
  obtain ⟨ax,bx,old⟩ := (full.exactRange _ _).mp ⟨_,sa,sb⟩
  obtain ⟨A',ra',free,bits,extra,off⟩ :=
    wing.patchWing H ki ij rp tp fi desc rd ((chart.space _).mp ax)
  obtain ⟨Y,patch⟩ := patchCentre H ki ia wing mid ((chart.space _).mp bx) bits T
  obtain ⟨s,sa',sy⟩ := (full.exactRange _ _).mpr ⟨(chart.space _).mpr ra',
    (chart.space _).mpr patch.raw,patch.withWing H ki ij mid old off bits extra⟩
  exact ⟨s,A',Y,sa',sy,free,patch.free⟩

/-- A uniform neighborhood of the two raw generators lifts into the
requested cylinder of the old typed code. -/
theorem OpenTypedChart.reopenFreeWing (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (rp : Representatives w a L W i p₂ r) (tp : Representatives w a L W j e₂ t)
    (fi : FibreInjection w a L W i f)
    (desc : ∀ u m, val f u m ↔ ∃ b, val q₂ u b ∧ val r b m) (dw : d ∈ w) :
    ∃ b, b ∈ w ∧ ∀ s D T A B D' T', val V₀ s A → val V₁ s B →
      RawAddressData w a D → RawAddressData w a T →
      RawAddressData w a D' → RawAddressData w a T' →
      FreeWing i j c₃ r f t D A → FreeCentre i c₀ p₀ q₀ T B →
      Near w I z o N b D D' → Near w I z o N b T T' →
      ∃ s' A' B', maps s' w w ∧ SameWord s s' d ∧ val V₀ s' A' ∧ val V₁ s' B' ∧
        FreeWing i j c₃ r f t D' A' ∧ FreeCentre i c₀ p₀ q₀ T' B' := by
  obtain ⟨l,lw,getCentre⟩ := wing.controlFreeCentre H hw num bank ki ia mid dw
  obtain ⟨h,hw',lh,dh⟩ := jointLength H hw lw dw
  obtain ⟨m,mw,getWing⟩ := wing.nearFreeWing H hw num bank ki ij rp tp fi desc hw'
  obtain ⟨b,bw,mb,lb⟩ := jointLength H hw mw lw
  refine ⟨b,bw,?_⟩
  intro s D T A B D' T' sa sb rd rt rd' rt' free centre nd nt
  obtain ⟨ax,bx,old⟩ := (full.exactRange _ _).mp ⟨_,sa,sb⟩
  have ra := (chart.space _).mp ax
  have rb := (chart.space _).mp bx
  obtain ⟨A',ra',free',bits,extra,off,na⟩ := getWing _ _ _ rd rd' ra old.2.2.1
    old.2.2.2.2.2.1 free (fun _ _ _ _ _ _ q => nd _ _ _ _ _ _ (mb _ q))
  obtain ⟨B',patch,nb⟩ := getCentre _ _ _ _ _ ra ra' rt rt' rb old centre bits
    (fun _ _ _ _ _ _ q => na _ _ _ _ _ _ (lh _ q))
    (fun _ _ _ _ _ _ q => nt _ _ _ _ _ _ (lb _ q))
  obtain ⟨s',gs,eq,sa',sb'⟩ := full.reopen _ _ _ _ _ _ sa sb
    ((chart.space _).mpr ra') ((chart.space _).mpr patch.raw)
    (patch.withWing H ki ij mid old off bits extra) dw
    (fun _ _ _ _ _ _ q => na _ _ _ _ _ _ (dh _ q)) nb.symm
  exact ⟨s',A',B',gs,eq,sa',sb',free',patch.free⟩

#print axioms CentrePatch.withWing
#print axioms OpenTypedChart.coverFreeWing
#print axioms OpenTypedChart.reopenFreeWing
end IU4102.Native
