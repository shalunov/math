import SharpMarkedFormulaDefinable
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpFreeBound : Formula → Nat
  | .eq i j | .mem i j => max i j + 1
  | .bot => 0
  | .imp p q => max (sharpFreeBound p) (sharpFreeBound q)
  | .all p => sharpFreeBound p

theorem sharp_finite_free_vars {X : Type} (r : X → X → Prop) (C : X → Prop)
    (f : Formula) (a b : Nat → X) (eq : ∀ i, i < sharpFreeBound f → a i = b i) :
    sharpClassSat r C a f ↔ sharpClassSat r C b f := by
  induction f generalizing a b with
  | eq i j =>
    simp only [sharpFreeBound] at eq
    simp only [sharpClassSat,eq i (by omega),eq j (by omega)]
  | mem i j =>
    simp only [sharpFreeBound] at eq
    simp only [sharpClassSat,eq i (by omega),eq j (by omega)]
  | bot => rfl
  | imp p q hp hq =>
    simp only [sharpFreeBound] at eq
    exact imp_congr (hp _ _ (fun i h => eq _ (by omega))) (hq _ _ (fun i h => eq _ (by omega)))
  | all p hp =>
    apply forall_congr'
    intro z
    apply imp_congr Iff.rfl
    apply hp
    intro i ih
    cases i with
    | zero => rfl
    | succ i =>
      change a i = b i
      exact eq i (by change i < sharpFreeBound p; omega)

theorem sharp_pad_finite_external_assignment {U A g d : V.obj}
    (gm : V.Map g V.omega U) (da : V.mem d A) (k : Nat)
    (all : ∀ i, i < k → V.mem (V.app g (sharpTag V i)) A) :
    ∃ h, V.Map h V.omega A ∧ ∀ i, i < k → V.app h (sharpTag V i) = V.app g (sharpTag V i) := by
  let I := sharpListSet V ((List.range k).map (sharpTag V))
  have memI (n : V.obj) : V.mem n I ↔ ∃ i, i < k ∧ n = sharpTag V i := by
    refine (sharp_list_set_iff V _ _).trans ?_
    constructor
    · intro h
      obtain ⟨i,hi,e⟩ := List.mem_map.mp h
      exact ⟨i,List.mem_range.mp hi,e.symm⟩
    · rintro ⟨i,hi,e⟩
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,e.symm⟩
  let R (n y : V.obj) := (V.mem n I ∧ V.atPair g n y) ∨ (¬ V.mem n I ∧ y = d)
  obtain ⟨h,rh⟩ := V.relate V.omega A (push I (push g (V.env d)))
    (fun s => (V.mem (s 0) (s 2) ∧ V.atPair (s 3) (s 0) (s 1)) ∨
      (¬ V.mem (s 0) (s 2) ∧ s 1 = s 4))
    (by int16410)
  change V.Rel V.omega A h R at rh
  obtain ⟨hm,rr⟩ := rh.map (fun n no => by
    by_cases nI : V.mem n I
    · obtain ⟨i,hi,rfl⟩ := (memI n).mp nI
      refine ⟨_,all i hi,.inl ⟨nI,(gm.2 _ no).2⟩,?_⟩
      rintro z _ (⟨_,h⟩|⟨bad,_⟩)
      · exact (map_at gm h).symm
      · exact (bad nI).elim
    · refine ⟨_,da,.inr ⟨nI,rfl⟩,?_⟩
      rintro z _ (⟨bad,_⟩|⟨_,eq⟩)
      · exact (nI bad).elim
      · exact eq)
  refine ⟨h,hm,fun i hi => ?_⟩
  have nI := (memI _).mpr ⟨i,hi,rfl⟩
  rcases rr _ (sharp_tag_natural V i) with ⟨_,h⟩|⟨bad,_⟩
  · exact (map_at gm h).symm
  · exact (bad nI).elim
end IU13B2.Dyadic.InternalTree.Loom
