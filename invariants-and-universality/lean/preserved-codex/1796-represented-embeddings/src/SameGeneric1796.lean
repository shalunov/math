import LinearObstruction1796

/-! Common filter calculation for the presentation classes in §17.9.6.
All conclusions about coded sets use the generic quotient. The separate
ordinary implication has its original ambient hypotheses. -/
noncomputable section
namespace IU1796
open Cardinal Filter EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost InvariantsUniversality.ModelHistory
universe u v
variable {M : Hull.{u}}

def PackageResults (G : Generic M C.{u}) : Prop :=
  (∀ A, Own M A → Based A → Groups.Interpreted G A) ∧
  Groups.Minimum G CountableBased ∧
  Groups.Minimum G (fun A => CountableBased A ∧ Commuting A) ∧
  Groups.Minimum G (fun A => Based A ∧ Commuting A) ∧
  (∀ T : Set GroupIdentity, Has M (ULift.up.{u} T) → NontrivialVariety.{u} T →
    Groups.Minimum G (fun A => CountableBased A ∧ Laws T A)) ∧
  (∀ p : ℝ, Has M (ULift.up.{u} p) → 2 < p → Groups.Minimum G (Presents p)) ∧
  ∀ F : Subfield ℝ, ∀ p : F, 2 < p → Groups.Excludes.{u,v} G F p

theorem packages (h : GCH.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, PackageResults.{u,v} G := by
  obtain ⟨_,_,a,b,c,d,e⟩ := ground_and_named h
  have tv (i : ULift.{u} (Set GroupIdentity)) :
      ∀ᶠ M in club, NontrivialVariety.{u} i.down → ∀ G : Generic M C.{u},
        Groups.Minimum G (fun A => CountableBased A ∧ Laws i.down A) := by
    by_cases hv : NontrivialVariety.{u} i.down
    · exact (Groups.minimum h (d i.down hv) (fun _ p => p.1.1)).mono fun _ m _ => m
    · exact Eventually.of_forall fun _ g => (hv g).elim
  have tp (i : ULift.{u} ℝ) :
      ∀ᶠ M in club, 2 < i.down → ∀ G : Generic M C.{u}, Groups.Minimum G (Presents i.down) := by
    by_cases hv : 2 < i.down
    · have hb (A : WTests.{u}) (p : Presents i.down A) : Based A := by
        obtain ⟨V,_,rfl⟩ := p
        exact (ZeroQuot.base V).1
      exact (Groups.minimum h (e i.down hv) hb).mono fun _ m _ => m
    · exact Eventually.of_forall fun _ g => (hv g).elim
  filter_upwards [Groups.interpreted,Groups.minimum h a (fun _ p => p.1),
    Groups.minimum h b (fun _ p => p.1.1),Groups.minimum h c (fun _ p => p.1),
    diagonalS tv,diagonalS tp,Groups.excludes.{u,v} h] with M r i j k t p z G
  exact ⟨r G,i G,j G,k G,fun T ht hv => t ⟨T⟩ ht hv G,fun x hx hp => p ⟨x⟩ hx hp G,z G⟩

def Readout {B : Type u} [CompleteBooleanAlgebra B] (G : Generic M B) : Prop :=
  Model G K fixedTheta ∧ InternalSize G (Cantor B) K ∧ Conclusion G K fixedTheta ∧
    Analysis.{u,v} G K fixedTheta

theorem cube_readout (h : GCH.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, Readout.{u,v} G ∧ PackageResults.{u,v} G := by
  obtain ⟨hk,hs,hc,hθ⟩ := IU1794.gch_axes h
  obtain ⟨tr,hr,_⟩ := FixedCardinal.cube_faces h
  have cc : ∀ᶠ M in club, ∀ G : Generic M C.{u}, InternalSize G (Cantor C) K →
      Conclusion G K fixedTheta := by
    have t := IU1794.Extension.conclusion hk hs hc tr
    rw [hθ] at t
    exact t
  filter_upwards [model (B := C.{u}) K fixedTheta, internal_size (Cantor C.{u}) K,
    power_of hr,cc,analysis.{u,v} (B := C) K fixedTheta,packages.{u,v} h] with M m i p c a g G
  have k := (i G).mpr (p G).enumeration
  exact ⟨⟨m G,k,c G k,a G (m G)⟩,g G⟩

def Projection (H : FilterOn M Cube.Condition.{u}) : Prop :=
  ∃ (R : Generic M (CohenAlgebra K)) (G : Generic M C),
    Projects (regular _) H R ∧ Projects Cube.cube H G ∧
    Readout.{u,v} R ∧ Readout.{u,v} G ∧ PackageResults.{u,v} G ∧
    ∀ i : Color K, ∀ n : N, In G (checked _ n) (Cube.real i) ↔
      In R (checked _ n) (Power.bits (κ := ℵ₀) (fun j => IU1637Cohen.bit ℵ₀ (i,j)))

def CommonCase : Prop :=
  ∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M Cube.Condition.{u})) ∧
    ∀ H : FilterOn M Cube.Condition, Projection.{u,v} H

theorem common_case (h : GCH.{u}) : CommonCase.{u,v} := by
  have t := missing_face_tables_17_9_4.1 h
  unfold CohenCase at t
  unfold CommonCase
  filter_upwards [t,project Cube.cube.{u},cube_readout.{u,v} h,
    analysis.{u,v} (B := CohenAlgebra K) K fixedTheta] with M r g c a
  refine ⟨r.1,fun H => ?_⟩
  obtain ⟨R,hR,m,hf,_,_,size,_,f⟩ := r.2 H
  obtain ⟨G,hG⟩ := g H
  exact ⟨R,G,hR,hG,⟨m,size,f,a R m⟩,(c G).1,(c G).2,
    fun i n => (Cube.bit hG i n).trans (hf i n).symm⟩

/-- The original ordinary implications and a nonempty shared-filter calculation.
No consistency assertion follows here from the club of hulls. -/
theorem same_generic_17_9_6 :
    (GCH.{u} → FixedCardinal.Positive K.{u} ∧ CommonCase.{u,v} ∧
      ∀ s : Hull.{u}, s.Countable → ∃ M : Hull.{u}, M.Countable ∧ s ⊆ M ∧
        ∃ H : FilterOn M Cube.Condition, Projection.{u,v} H) ∧
    (K.{u} = 𝔠 → IU179.FaceNumbers K.{u} fixedTheta → Negative K.{u} ∧ ExactLists K.{u}) ∧
    ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ →
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H),
      CompleteSpace H ∧ (∃ S : Set H, _root_.Dense S ∧ #↥S ≤ κ) ∧ ClarksonHost.RealClarkson 2 H ∧
      ∀ (D : Type u) [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D],
        (∃ S : Set D, _root_.Dense S ∧ #↥S ≤ κ) → ClarksonHost.RealClarkson 2 D →
          Nonempty (D →ₗᵢ[ℝ] H) := by
  refine ⟨fun h => ⟨(ground_and_named h).1,common_case h,?_⟩,ordinary_shkarin.{u}.2⟩
  intro s hs
  obtain ⟨M,hc,sub,p⟩ := cofinal (common_case.{u,v} h) hs
  obtain ⟨H⟩ := p.1 hc
  exact ⟨M,hc,sub,H,p.2 H⟩

end IU1796
