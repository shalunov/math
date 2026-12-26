import MBV.FilFinishPad

/-! A single valency-preserving host, on every context in the same algebra. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P U : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage ρ
local notation "N" => Name B
local notation "lab" => ordLabel ρ.ord

/-- The host name is chosen before the context and the guest. Each
embedding is a relation name on that full context. -/
theorem lift_one {l : Levels ρ} {L : Lifted P ρ U} (hr : ρ.IsSingular)
    (hu : LiftUniversal L l) :
    (∃ H : N, CapName l H ⊤ ∧ ∀ c (X : N), CapName l X c →
      ∃ E, ValEmbeddingAt lab c X H E) ∧
    ∀ c : B, c ≠ ⊥ → namedValNumber l c = 1 := by
  obtain ⟨H,hH,allG⟩ := lift_matrix_one hr hu
  let Y := H.readGraph lab
  have hY : CapName l Y ⊤ := read_capped hH
  have universal (c : B) (X : N) (hX : CapName l X c) :
      ∃ E, ValEmbeddingAt lab c X Y E := by
    obtain ⟨_,G,hG,hread⟩ := hX
    obtain ⟨f,hf⟩ := allG G hG
    have hhost (x y : V) : c ⊓ H.bit x y =
        c ⊓ mem (pair (check (lab x)) (check (lab y))) Y := by
      unfold Y
      rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read lab (ordLabel_inj _)]
    exact ⟨_,(hf.shrink (show c ≤ ⊤ from le_top)).to_embedding (ordLabel_inj _) hread hhost⟩
  refine ⟨⟨Y,hY,universal⟩,?_⟩
  intro c hc
  have one : NamedValCover l PUnit.{u+1} c := by
    refine ⟨fun _ => Y,fun _ => hY.restrict le_top,?_⟩
    intro d X hX p _ hp
    exact ⟨p,le_rfl,PUnit.unit,universal (condition p) X (hX.restrict hp)⟩
  have hit : (1 : Cardinal.{u}) ∈ {k | ∃ J : Type u, #J = k ∧ NamedValCover l J c} :=
    ⟨PUnit.{u+1},mk_punit,one⟩
  refine (csInf_le' hit).antisymm (le_csInf ⟨_,hit⟩ ?_)
  rintro _ ⟨J,rfl,_,_,cover⟩
  have some_p : ∃ p : P, condition p ≤ c := by
    by_contra hn
    exact hc (bot_unique (fun p hp => (hn ⟨p,(condition_le_iff _ _).mpr hp⟩).elim))
  obtain ⟨p,hp⟩ := some_p
  obtain ⟨_,_,j,_⟩ := cover ⊤ Y hY p hp le_top
  exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨j⟩)

/-- The matrix counts on individual conditions and for one fixed global
family. Inhabitedness is needed only for the global lower bound. -/
theorem lift_matrix_numbers {l : Levels ρ} {L : Lifted P ρ U} (hr : ρ.IsSingular)
    (hu : LiftUniversal L l) :
    (∀ p : P, valNumber l p = 1) ∧
    (Nonempty P → globalValNumber (P := P) l = 1) := by
  obtain ⟨H,hH,allG⟩ := lift_matrix_one hr hu
  have cover : GlobalValCover (P := P) l PUnit.{u+1} := by
    refine ⟨fun _ => H,fun _ => hH,?_⟩
    intro G hG p
    obtain ⟨f,hf⟩ := allG G hG
    exact ⟨p,le_rfl,PUnit.unit,f,hf.shrink le_top⟩
  constructor
  · intro p
    obtain ⟨K,hK,allK⟩ := cover
    have hit : (1 : Cardinal.{u}) ∈ {k | ∃ J : Type u, #J = k ∧ ValCover l J p} :=
      ⟨PUnit.{u+1},mk_punit,K,hK,fun G hG q _ => allK G hG q⟩
    refine (csInf_le' hit).antisymm (le_csInf ⟨_,hit⟩ ?_)
    rintro _ ⟨J,rfl,_,_,cov⟩
    obtain ⟨_,_,j,_⟩ := cov H hH p le_rfl
    exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨j⟩)
  · rintro ⟨p⟩
    have hit : (1 : Cardinal.{u}) ∈
        {k | ∃ J : Type u, #J = k ∧ GlobalValCover (P := P) l J} :=
      ⟨PUnit.{u+1},mk_punit,cover⟩
    refine (csInf_le' hit).antisymm (le_csInf ⟨_,hit⟩ ?_)
    rintro _ ⟨J,rfl,_,_,cov⟩
    obtain ⟨_,_,j,_⟩ := cov H hH p
    exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨j⟩)

#check lift_one
#check lift_matrix_numbers
#print axioms lift_one
#print axioms lift_matrix_numbers
end MixedBV
end
