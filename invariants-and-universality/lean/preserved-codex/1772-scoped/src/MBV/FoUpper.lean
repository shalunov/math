import MBV.FoMetric

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
namespace Wood
open scoped Classical
local notation "L" => ordLabel ρ.ord
variable {l : Levels ρ} {X Y : Name (PosetRO P)} {c d : PosetRO P}

/-- Use the identity on a piece where both adjacency tables agree.
This one relation name witnesses every metric comparison. -/
theorem matching {G : BooleanSimpleGraph B V}
    (gx : ∀ x y, c ⊓ G.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) X)
    (gy : ∀ x y, c ⊓ G.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) Y) :
    ∃ E, IsoAt ρ c X Y E := by
  let f (x v : V) : B := if x = v then ⊤ else ⊥
  have left (d : B) (x y i : V) (ne : x ≠ y) : d ⊓ f x i ⊓ f y i = ⊥ := by
    by_cases h : x = i
    · subst i
      simp [f,ne.symm]
    simp [f,h]
  have right (d : B) (x i j : V) (ne : i ≠ j) : d ⊓ f x i ⊓ f x j = ⊥ := by
    by_cases h : x = i
    · subst i
      simp [f,ne]
    simp [f,h]
  have val : ValMapAt c G G f := by
    refine ⟨⟨fun x => le_iSup_of_le x (by simp [f]),right _,left _,?_⟩,?_⟩
    · intro x y i j
      rcases eq_or_ne x i with rfl|h
      · rcases eq_or_ne y j with rfl|h'
        · rfl
        simp [f,h']
      simp [f,h]
    intro x v
    refine ⟨f,?_,left _,right _⟩
    intro y
    apply le_iSup_of_le y
    rcases eq_or_ne x v with rfl|h
    · simp [f]
    simp [f,h]
  refine ⟨graphMatrix L f,val.to_embedding (ordLabel_inj _) gx gy,?_⟩
  intro x y v w n
  dsimp only
  rw [assignedPairRead,assignedPairRead,ground_graphMatrix_read L (ordLabel_inj _),
    ground_graphMatrix_read L (ordLabel_inj _)]
  rcases eq_or_ne x v with rfl|hx
  · rcases eq_or_ne y w with rfl|hy
    · simp only [f,ite_eq_left rfl,inf_top_eq]
      exact same_distances (fun u z => (gx u z).symm.trans (gy u z)) n x y
    simp [f,hy]
  simp [f,hx]

theorem upper {t : Cardinal.{u}} (hr : ℵ₀ ≤ ρ) (l : Levels ρ)
    (bank : Bank P ρ t) (d : B) : ∃ J : Type u, #J ≤ t ∧ Cover l J d := by
  obtain ⟨J,size,H,hH,read⟩ := forest_bank hr l bank
  refine ⟨J,size,fun j => (H j).readGraph L,
    fun j => (read_forest (hH j).1 (hH j).2).shrink le_top,?_⟩
  intro c X hX p _ hp
  obtain ⟨G,cap,ac,eq⟩ := hX.normal
  obtain ⟨q,hq,j,matchAt⟩ := read G cap ac p
  refine ⟨q,hq,j,matching (G := G) ?_ ?_⟩
  · intro x y
    rw [eq,← inf_assoc,inf_eq_left.mpr ((condition_mono hq).trans hp)]
  intro x y
  change condition q ⊓ G.bit x y = condition q ⊓ mem (pair (check (L x)) (check (L y))) ((H j).readGraph L)
  rw [matchAt,BooleanSimpleGraph.readGraph,ground_graphMatrix_read L (ordLabel_inj _)]

#print axioms matching
#print axioms upper
end Wood
end MixedBV
end
