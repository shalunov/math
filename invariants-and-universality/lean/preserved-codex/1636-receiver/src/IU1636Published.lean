import IU1636WName
import IU1636Application
import IU1636Cardinal
import IU1636Collapse
import IU1636FinalPowers

/-! Published realization for the two square projections. The real
decoder, its named bit tests and the ordinal singleton share one algebra. -/
noncomputable section
namespace IU.Model1636
open Cardinal EastonBV EastonBV.Name IU1631 IU1633 IU1633.Names IU.Root

variable {B : Type} [CompleteBooleanAlgebra B]

def NamedBits (D : Name B) : Prop :=
  ∀ n : ℕ, ∃ W : Name B, sub W (space B (Fin 2)) = ⊤ ∧ NamedFSigma (Fin 2) W ∧
    ∀ x : Fin 2 → RealName B, test W x = readRows (test D) x n

def RealTargets (D : Name B) : Prop :=
  ∀ a : Square → RealName B, ∃ f : Fin 2 → Labels → RealName B,
    ∀ x, a x = readRows (test D) (fun i => f i (axis i x))

theorem named_bits {D : Name B} (hD : NamedFSigma (Fin 2) D) : NamedBits D := by
  obtain ⟨w,hw⟩ := (fsigma_iff (Fin 2) D).mpr hD
  intro n
  let T := fun x : Fin 2 → RealName B => readRows (test D) x n
  have h : FSigma T := by
    refine ⟨fun m => rowWeight n (w m), fun x => ?_⟩
    exact (hw (fun i => row (x i) n)).trans
      (iSup_congr fun m => congrArg (fun b : B => bᶜ) (openValue_row n (w m) x).symm)
  obtain ⟨W,hW,e⟩ := (test_iff T).mp (fsigma_ext h)
  refine ⟨W,hW,(fsigma_iff (Fin 2) W).mp ?_,fun x => congrFun e x⟩
  rwa [e]

theorem graph_value (ch : Cardinal.continuum = nu)
    (G : GraphCode lam) (hG : ∀ H : GraphCode lam, Nonempty (H.graph ↪g G.graph)) :
    (systemAt lam).v lam = ↑(1 : Cardinal.{0}) := by
  obtain ⟨F,hF⟩ := ground_square (countable_power_of_ch ch) G hG
  refine (v_one _ uncountable_lam.le).mpr (ground_one.mpr ⟨F,fun a => ?_⟩)
  obtain ⟨f,hf⟩ := hF a
  exact ⟨f,fun x => (hf x).symm⟩

/-- The two-valued algebra, where W-name covers mean ordinary covers. -/
theorem prop_one (hp : lam ^ ℵ₀ = lam) :
    NamedOne Prop lam ↔ (systemAt lam).v lam = ↑(1 : Cardinal.{0}) := by
  have hc : CCC Prop := fun S _ => Set.to_countable S
  have hd : DensityLE Prop lam := by
    refine ⟨Set.univ,?_,fun b hb => ⟨b,Set.mem_univ _,hb,le_rfl⟩⟩
    rw [mk_univ,mk_Prop]
    exact (natCast_le_aleph0 (n := 2)).trans uncountable_lam.le
  have h := ((((exactTransfer lam uncountable_lam.le).1 Prop).2.2 hd).2 hc hp).systems
    (systemAt lam)
  rw [v_one _ uncountable_lam.le]
  exact ⟨fun ⟨L,hL⟩ => h.descend _ ⊤ bot_lt_top L hL.ge, h.ascend _⟩

/-- All components refer to the same realization and the same test. -/
def Realized (D : Name B) : Prop :=
  CCC B ∧ DensityLE B lam ∧ NamedContinuum B lam ∧
  (∀ μ : Cardinal.{0}, ℵ₀ < μ → (cardinalCollapseTruth μ : B) = ⊥) ∧
  FinalPower B nu theta ∧ FinalPower B lam theta ∧
  sub D (space B (Fin 2)) = ⊤ ∧ NamedFSigma (Fin 2) D ∧
  universalTruth (X := fun _ => Labels) axis D = ⊤ ∧
  NamedBits D ∧ RealTargets D ∧ NamedOne B lam

theorem realize_published (ch : Cardinal.continuum = nu)
    (hν : (2 : Cardinal.{0}) ^ nu = theta) (hΛ : (2 : Cardinal.{0}) ^ lam = theta)
    (hv : (systemAt lam).v lam = ↑(1 : Cardinal.{0})) :
    ∃ (D : Type) (_ : CompleteBooleanAlgebra D) (_ : Nontrivial D),
      ∃ W : Name D, Realized W := by
  have hp := countable_power_of_ch ch
  obtain ⟨D,inst,nt,hc,hd,hcont,W,hsub,hfs,hu⟩ :=
    (IU1633.uni_fsigma (X := fun _ => Labels) axis uncountable_lam.le hp).1.mp hv
  have htest := (truth_iff (X := fun _ => Labels) axis W).mpr hu
  have htr := (((exactTransfer lam uncountable_lam.le).1 D).2.2 hd).2 hc hp
  have hl := ((continuum_iff uncountable_lam.le hp hc hd).mpr hcont).2.1
  exact ⟨D,inst,nt,W,hc,hd,hcont,ccc_cardinals hc,
    final_power (aleph0_le_aleph 1) uncountable_lam.le htr.size lam_lt_theta.le hν hc,
    final_power uncountable_lam.le uncountable_lam.le htr.size lam_lt_theta.le hΛ hc,
    hsub,hfs,hu,named_bits hfs,readRows_universal htest,
    namedSingleton uncountable_lam.le hl htest (realNameBound hp htr.size)⟩

#print axioms named_bits
#print axioms graph_value
#print axioms prop_one
#print axioms realize_published
end IU.Model1636
