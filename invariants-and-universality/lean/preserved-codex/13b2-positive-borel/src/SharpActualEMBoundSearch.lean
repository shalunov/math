import SharpActualEMDepthBase
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Insert a search bound between the candidate and its parameter,
preserving the complete environment of the original formula. -/
private theorem emSearchMiss (V : ZFCModel.{0}) (φ : Formula) :
    V.D (fun s => ¬ ∃ j, V.mem j (s 0) ∧
      φ.holds V.mem (push j (push (s 1) (fun n => s (n+2))))) := by
  apply D.neg
  apply D.some
  apply D.both (D.atom V 0 1)
  let r := push 0 (push 2 (fun n : Nat => n + 3))
  refine ⟨sharpRename r φ,fun s => (sharp_rename V.mem φ r s).trans ?_⟩
  have eq : s ∘ r = push (s 0) (push (s 2) (fun n => s (n+3))) := by
    funext n
    rcases n with _|_|n <;> rfl
  rw [eq]

/-- A simultaneous strict bound for ordinal searches over a set of
parameters. Failure to find a witness below the bound would persist
cofinally, contradicting the existence of any ordinal witness. -/
theorem sharp_actual_em_bound_search {V : ZFCModel.{0}} (D : V.obj)
    (P : V.obj → V.obj → Prop)
    (pd : ∃ (φ : Formula) (s : Nat → V.obj),
      ∀ d i, φ.holds V.mem (push i (push d s)) ↔ P d i) :
    ∃ k, V.Ordinal k ∧ ∀ d, V.mem d D → (∃ i, V.Ordinal i ∧ P d i) →
      ∃ i, V.mem i k ∧ P d i := by
  obtain ⟨φ,s,sat⟩ := pd
  let miss (d i : V.obj) := ¬ ∃ j, V.mem j i ∧ P d j
  have md : ∃ (ψ : Formula) (u : Nat → V.obj),
      ∀ d i, ψ.holds V.mem (push i (push d u)) ↔ miss d i := by
    obtain ⟨ψ,test⟩ := emSearchMiss V φ
    refine ⟨ψ,s,fun d i => (test (push i (push d s))).trans ?_⟩
    exact not_congr (exists_congr fun j => and_congr Iff.rfl (sat d j))
  obtain ⟨k,ok,late⟩ := sharp_actual_em_pigeonhole_bound D md
  refine ⟨V.succ k,sharp_em_succ_ordinal ok,?_⟩
  rintro d dd ⟨i,oi,pi⟩
  apply Classical.byContradiction
  intro none
  obtain ⟨j,no,ij⟩ := late _ _ dd none (sharp_em_succ_ordinal ok)
    ((V.mem_succ _ _).mpr (.inr rfl)) i oi
  exact no ⟨i,ij,pi⟩

/-- A single ordinal bounds the search for every realized word witness
at the given mark and parameter, independently of the realizing level. -/
theorem sharp_actual_em_word_search (V : ZFCModel.{0}) (A γ : V.obj)
    (P : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Prop)
    (pd : ∀ b w j : Nat, sharpEMUniform (fun M s => P M (s b) (s w) (s j))) :
    ∃ k, V.Ordinal k ∧ ∀ σ τ L R i, let w := sharpEMWordWitness V γ σ τ L R
      sharpEMWordPoint V A w i → (∃ j, V.Ordinal j ∧ P V A w j) →
        ∃ j, V.mem j k ∧ P V A w j := by
  obtain ⟨B,pp⟩ := sharp_actual_em_paired_pool V
  obtain ⟨Q,wp⟩ := sharp_actual_em_word_pool V A γ
  obtain ⟨T,tt⟩ := V.cartesian Q Q
  obtain ⟨H,ht⟩ := V.cartesian B T
  obtain ⟨D,dt⟩ := V.cartesian (V.pair γ γ) H
  obtain ⟨φ,sat⟩ := pd 2 1 0
  obtain ⟨k,ok,search⟩ := sharp_actual_em_bound_search D (P V A)
    ⟨φ,V.env A,fun w j => sat V (push j (push w (V.env A)))⟩
  refine ⟨k,ok,fun σ τ L R i pi => search _ ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pair,_,_,_,_,⟨_,m⟩,⟨_,_,_,f,_,l⟩,_,_,_,t,_,u⟩ :=
    sharp_actual_em_word_rows_iff.mp pi
  have p := pp _ _ _ _ (sharp_actual_em_paired_rows_iff.mpr ⟨_,_,_,_,pair⟩)
  have q := (tt (V.ordered L R)).mpr ⟨_,_,wp _ _ _ _ _ _ _ _ _ _ _ _ m f l,
    wp _ _ _ _ _ _ _ _ _ _ _ _ m t u,rfl⟩
  have h := (ht (V.ordered (V.ordered σ τ) (V.ordered L R))).mpr ⟨_,_,p,q,rfl⟩
  exact (dt _).mpr ⟨γ,_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),h,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
