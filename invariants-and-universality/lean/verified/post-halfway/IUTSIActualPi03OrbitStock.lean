import IUTSICosetPi03TestsStock
import IUClosedBookGraphStock
import IUGdeltaPolishSubtypeStock

namespace InvariantsUniversality.NonarchimedeanTSI
open Set Function Filter Topology TopologicalSpace MeasureTheory
open MarkedFreeze.ExhaustionRoster (IsPi03)
open scoped Classical Topology
noncomputable section
universe u v w

theorem closed_book_subspace_baire {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {I : Type v} [Countable I] (D : I→Set X) (hD : ∀ i,IsClosed (D i))
    {L : Set (BookGraph D)} (hL : IsClosed L) : BaireSpace L := by
  let : PolishSpace Bool := PolishSpace.mk
  let : PolishSpace (BookGraph D) := gdelta_polish_subtype (isGδ_bookGraph D hD)
  let : PolishSpace L := hL.polishSpace
  infer_instance

variable {G : Type u} [Group G] [TopologicalSpace G] [BaireSpace G]
variable {X : Type v} [TopologicalSpace X] [PolishSpace X] [MulAction G X] [ContinuousSMul G X]

def orbitSet (G : Type u) [Group G] [MulAction G X] (x : X) : Set X :=
  range (fun g : G=>g • x)

omit [TopologicalSpace G] [BaireSpace G] [TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X] in
theorem orbitSet_invariant (x z : X) (g : G) : g • z∈orbitSet G x ↔ z∈orbitSet G x := by
  constructor
  · rintro ⟨k,hk⟩
    change k • x=g • z at hk
    exact ⟨g⁻¹*k,by change (g⁻¹*k) • x=z; rw [mul_smul,hk,inv_smul_smul]⟩
  · rintro ⟨k,rfl⟩
    exact ⟨g*k,mul_smul ..⟩

def TestBookIndex (B : QuotientChartBasis.{u,w} G) := Bool×ℕ×ℕ×FiberIndex B

def dualOrbitBook (B : QuotientChartBasis.{u,w} G) (F : Bool→ℕ→ℕ→Set X)
    (i : TestBookIndex B) : Set X :=
  forcingClosed B (F i.1 i.2.1 i.2.2.1) i.2.2.2

omit [BaireSpace G] [PolishSpace X] in
theorem dualOrbitBook_closed (B : QuotientChartBasis.{u,w} G) (F : Bool→ℕ→ℕ→Set X)
    (hF : ∀ s m j,IsClosed (F s m j)) (i : TestBookIndex B) :
    IsClosed (dualOrbitBook B F i) := forcingClosed_isClosed B (hF ..) _

omit [BaireSpace G] [PolishSpace X] in
theorem liftOrbitBook_continuous (B : QuotientChartBasis.{u,w} G)
    (F : Bool→ℕ→ℕ→Set X) (x : X) :
    Continuous (fun g : G=>liftBook (dualOrbitBook B F) (g • x)) := by
  apply Continuous.subtype_mk
  apply (continuous_id.smul continuous_const).prodMk
  apply continuous_pi
  intro i
  exact (continuous_boolIndicator_iff_isClopen _).mpr
    (forcingClosed_action_preimage_clopen B (F i.1 i.2.1 i.2.2.1) i.2.2.2 x)

omit [PolishSpace X] in
theorem lifted_orbit_gdelta (B : QuotientChartBasis.{u,w} G) [∀ n,Countable (B.K n)]
    (F : Bool→ℕ→ℕ→Set X) (hF : ∀ s m j,IsClosed (F s m j)) (s : Bool) (x : X)
    (hBook : orbitSet G x=⋂ m,⋃ j,F s m j) :
    IsGδ (range (fun g : G=>liftBook (dualOrbitBook B F) (g • x))) := by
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
  have he : range (fun g : G=>liftBook D (g • x)) = ⋂ m,⋂ a,⋃ j,⋃ b,E a m j b := by
    ext p
    obtain ⟨t,rfl⟩ := liftBook_surjective D p
    have h0 : liftBook D t∈range (fun g : G=>liftBook D (g • x)) ↔ t∈orbitSet G x := by
      constructor
      · rintro ⟨g,hg⟩
        exact ⟨g,congrArg (fun p : BookGraph D=>p.val.1) hg⟩
      · rintro ⟨g,rfl⟩
        exact mem_range_self g
    rw [h0,invariant_pi03_coset_exact B (F s) (hF s) hBook (fun g z=>orbitSet_invariant x z g)]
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

theorem actual_pi03_orbits_reflected (B : QuotientChartBasis.{u,w} G) [∀ n,Countable (B.K n)]
    (U : ℕ→Set X) (hU : IsTopologicalBasis (range U)) {x y : X}
    (h : ∀ n,LevelReadOrbit (B.K n) (quotientHitRead (B.q n) U x)
      (quotientHitRead (B.q n) U y))
    (hx : IsPi03 (orbitSet G x)) (hy : IsPi03 (orbitSet G y)) : y∈orbitSet G x := by
  obtain ⟨F₀,hF₀,hX⟩ := hx
  obtain ⟨F₁,hF₁,hY⟩ := hy
  let F (s : Bool) := if s then F₁ else F₀
  have hF (s : Bool) : ∀ m j,IsClosed (F s m j) := by cases s; exacts [hF₀,hF₁]
  let : Countable (FiberIndex B) := inferInstanceAs (Countable (Σ n,B.K n))
  let : Countable (TestBookIndex B) := inferInstanceAs (Countable (Bool×ℕ×ℕ×FiberIndex B))
  let D := dualOrbitBook B F
  let O (z : X) : Set (BookGraph D) := range (fun g : G=>liftBook D (g • z))
  have hX' : IsGδ (O x) := lifted_orbit_gdelta B F hF false x hX
  have hY' : IsGδ (O y) := lifted_orbit_gdelta B F hF true y hY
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
  let Ax : Set L := Subtype.val ⁻¹' O x
  let Ay : Set L := Subtype.val ⁻¹' O y
  have gx : IsGδ Ax := hX'.preimage continuous_subtype_val
  have gy : IsGδ Ay := hY'.preimage continuous_subtype_val
  have dx : Dense Ax := by simp [Ax,L,Subtype.dense_iff,inter_eq_right.mpr subset_closure]
  have dy : Dense Ay := by simp [Ay,L,hClos,Subtype.dense_iff,inter_eq_right.mpr subset_closure]
  obtain ⟨z,hzx,hzy⟩ := (dx.inter_of_Gδ gx gy dy).nonempty
  obtain ⟨g,hg⟩ := (show z.val∈O x from hzx)
  obtain ⟨k,hk⟩ := (show z.val∈O y from hzy)
  have he : g • x=k • y := by
    exact congrArg (fun a : BookGraph D=>a.val.1) (hg.trans hk.symm)
  exact ⟨k⁻¹*g,by change (k⁻¹*g) • x=y; rw [mul_smul,he,inv_smul_smul]⟩

end
end InvariantsUniversality.NonarchimedeanTSI

#print axioms InvariantsUniversality.NonarchimedeanTSI.actual_pi03_orbits_reflected
