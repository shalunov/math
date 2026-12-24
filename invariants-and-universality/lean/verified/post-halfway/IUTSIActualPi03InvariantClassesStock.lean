import IUTSIActualPi03OrbitStock

namespace InvariantsUniversality.NonarchimedeanTSI
open Set Function Filter Topology TopologicalSpace MeasureTheory
open MarkedFreeze.ExhaustionRoster (IsPi03)
open scoped Classical Topology
noncomputable section
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [BaireSpace G]
variable {X : Type v} [TopologicalSpace X] [PolishSpace X] [MulAction G X] [ContinuousSMul G X]

omit [PolishSpace X] in
theorem lifted_invariant_class_gdelta (B : QuotientChartBasis.{u,w} G) [∀ n,Countable (B.K n)]
    (F : Bool→ℕ→ℕ→Set X) (hF : ∀ s m j,IsClosed (F s m j)) (s : Bool) (A : Set X)
    (hBook : A=⋂ m,⋃ j,F s m j)
    (hInv : ∀ (g : G) (x : X),g • x∈A ↔ x∈A) :
    IsGδ {p : BookGraph (dualOrbitBook B F) | p.val.1∈A} := by
  let D := dualOrbitBook B F
  let E (a : FiberIndex B) (m j : ℕ) (b : FiberIndex B) : Set (BookGraph D) :=
    if fiberAt B b⊆fiberAt B a then {p | p.val.2 (s,m,j,b)=true} else ∅
  have ho (a : FiberIndex B) (m j : ℕ) (b : FiberIndex B) : IsOpen (E a m j b) := by
    unfold E
    split_ifs
    · change IsOpen ((fun p : BookGraph D=>p.val.2 (s,m,j,b)) ⁻¹' ({true} : Set Bool))
      have hc : Continuous (fun p : BookGraph D=>p.val.2 (s,m,j,b)) :=
        (continuous_apply (s,m,j,b)).comp (continuous_snd.comp continuous_subtype_val)
      exact (isOpen_discrete _).preimage hc
    · exact isOpen_empty
  let : Countable (FiberIndex B) := inferInstanceAs (Countable (Σ n,B.K n))
  have he : {p : BookGraph D | p.val.1∈A} = ⋂ m,⋂ a,⋃ j,⋃ b,E a m j b := by
    ext p
    obtain ⟨t,rfl⟩ := liftBook_surjective D p
    change t∈A ↔ (liftBook D t ∈ ⋂ m,⋂ a,⋃ j,⋃ b,E a m j b)
    rw [invariant_pi03_coset_exact B (F s) (hF s) hBook hInv]

    simp only [mem_iInter,mem_iUnion]
    apply forall_congr'
    intro m
    apply forall_congr'
    intro a
    apply exists_congr
    intro j
    apply exists_congr
    intro b
    by_cases h : fiberAt B b⊆fiberAt B a <;> simp [E,h,liftBook,closedBitBook,D,dualOrbitBook]
    split_ifs <;> simp_all
  rw [he]
  exact IsGδ.iInter fun m=>IsGδ.iInter_of_isOpen fun a=>isOpen_iUnion fun j=>isOpen_iUnion (ho a m j)

theorem actual_pi03_invariant_classes_reflected (B : QuotientChartBasis.{u,w} G)
    [∀ n,Countable (B.K n)] (U : ℕ→Set X) (hU : IsTopologicalBasis (range U))
    (H : Setoid X) (hInv : ∀ (x z : X) (g : G),H x (g • z) ↔ H x z)
    {x y : X} (h : ∀ n,LevelReadOrbit (B.K n) (quotientHitRead (B.q n) U x)
      (quotientHitRead (B.q n) U y))
    (hx : IsPi03 {z | H x z}) (hy : IsPi03 {z | H y z}) : H x y := by
  obtain ⟨F₀,hF₀,hX⟩ := hx
  obtain ⟨F₁,hF₁,hY⟩ := hy
  let F (s : Bool) := if s then F₁ else F₀
  have hF (s : Bool) : ∀ m j,IsClosed (F s m j) := by cases s; exacts [hF₀,hF₁]
  let : Countable (FiberIndex B) := inferInstanceAs (Countable (Σ n,B.K n))
  let : Countable (TestBookIndex B) := inferInstanceAs (Countable (Bool×ℕ×ℕ×FiberIndex B))
  let D := dualOrbitBook B F
  let C (z : X) : Set (BookGraph D) := {p | H z p.val.1}
  let O (z : X) : Set (BookGraph D) := range (fun g : G=>liftBook D (g • z))
  have hX' : IsGδ (C x) := lifted_invariant_class_gdelta B F hF false _ hX
    (fun g z=>hInv x z g)
  have hY' : IsGδ (C y) := lifted_invariant_class_gdelta B F hF true _ hY
    (fun g z=>hInv y z g)
  have hSub (z : X) : O z⊆C z := by
    rintro _ ⟨g,rfl⟩
    exact (hInv z z g).mpr (H.refl _)
  have htr (W : Set (BookGraph D)) (hW : IsOpen W) :
      (W∩O x).Nonempty ↔ (W∩O y).Nonempty := by
    have hZ (z : X) : (W∩O z).Nonempty ↔ ¬IsMeagre {g : G | liftBook D (g • z)∈W} := by
      have he : IsOpen {g : G | liftBook D (g • z)∈W} :=
        hW.preimage (liftOrbitBook_continuous B F z)
      constructor
      · rintro ⟨_,hw,⟨g,rfl⟩⟩
        exact not_isMeagre_of_isOpen he ⟨g,hw⟩
      · intro h
        obtain ⟨g,hg⟩ := nonempty_of_not_isMeagre h
        exact ⟨liftBook D (g • z),hg,mem_range_self g⟩
    rw [hZ,hZ]
    exact fSigma_test_transfer B U hU h (open_liftBook_preimage D (dualOrbitBook_closed B F hF) hW)
  have hClos : closure (O x)=closure (O y) := by
    ext p
    rw [mem_closure_iff,mem_closure_iff]
    exact forall_congr' fun W=>imp_congr_right fun hW=>imp_congr_right fun _=>htr W hW
  let L := closure (O x)
  have : BaireSpace L := closed_book_subspace_baire D (dualOrbitBook_closed B F hF) isClosed_closure
  have : Nonempty L := ⟨⟨liftBook D ((1:G) • x),subset_closure (mem_range_self (1:G))⟩⟩
  let Ax : Set L := Subtype.val ⁻¹' C x
  let Ay : Set L := Subtype.val ⁻¹' C y
  have gx : IsGδ Ax := hX'.preimage continuous_subtype_val
  have gy : IsGδ Ay := hY'.preimage continuous_subtype_val
  have dx : Dense Ax := by
    have hox : Dense ((Subtype.val : L→BookGraph D) ⁻¹' O x) := by
      simp [L,Subtype.dense_iff,inter_eq_right.mpr subset_closure]
    exact hox.mono (preimage_mono (hSub x))
  have dy : Dense Ay := by
    have hoy : Dense ((Subtype.val : L→BookGraph D) ⁻¹' O y) := by
      simp [L,hClos,Subtype.dense_iff,inter_eq_right.mpr subset_closure]
    exact hoy.mono (preimage_mono (hSub y))
  obtain ⟨z,hzx,hzy⟩ := (dx.inter_of_Gδ gx gy dy).nonempty
  exact H.trans (show H x z.val.val.1 from hzx) (H.symm (show H y z.val.val.1 from hzy))

end
end InvariantsUniversality.NonarchimedeanTSI

#print axioms InvariantsUniversality.NonarchimedeanTSI.actual_pi03_invariant_classes_reflected
