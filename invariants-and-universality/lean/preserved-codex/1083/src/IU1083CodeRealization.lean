import IU1083PullCylinder

/-! The original candidate relation, the exact Codes structure and the
absolute fair price of every genuine ground code. -/
noncomputable section
namespace IU1083.FO
open IU1082 IUActualGroundForcing ZFSet Represented Numbers Text Streams Boundary Counts Cylinder
open MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal

def CandidateWord (M A d W p v : Z) :=
  ∃ n ∈ W, ∃ i ∈ W, p = pair n i ∧ Starts M i v ∧ ∃ k ∈ M, Plus n i k ∧
    ∃ y ∈ M, Pulled M A d v y ∧ Below M y k

theorem candidates : ∀ᶠ M in finiteZFC, ∀ a, source a ∈ M → pool M a ∈ M := by
  have h : Represented (fun M (e : Env 5) =>
      CandidateWord M (e 2) (e 3) (e 4) (e 0) (e 1)) := by
    unfold CandidateWord
    apply existsIn
    apply existsIn
    apply both
    · apply pairEq
    apply both
    · apply starts_def
    apply Represented.some
    apply both
    · apply plus_def
    apply Represented.some
    apply both
    · apply pulled_def
    · apply below_def
  filter_upwards [basic,arithmetic,ground,parts,pull_mem,below,h.pairs]
    with M b r g f p q s a ha
  have hm := s _ (((nilIn.push b.infinity).push (tail_mem b r ha)).push ha)
    _ (g.prod b.infinity b.infinity) _ r.words_mem
  change pairSep (CandidateWord M (source a) (tail a) ZFSet.omega)
    (prod ZFSet.omega ZFSet.omega) words ∈ M at hm
  convert hm using 1
  apply ZFSet.ext
  intro z
  rw [pool,mem_pairSep,mem_pairSep]
  refine exists_congr fun x => and_congr_right fun _ => exists_congr fun y =>
    and_congr_right fun hy => and_congr_right fun _ => ?_
  obtain ⟨w,rfl⟩ := mem_range.mp hy
  have price (n i : ℕ) : Below M ((cylinderCode w).pullBit a).raw (nat (n+i)) ↔
      IU1083.Bracket.Small M ((cylinderCode w).pullBit a) (rate n i) := by
    rw [q _ (p a ha w),err,pow_add,rate]
  constructor
  · rintro ⟨n,i,rfl,t,e,h,u⟩
    obtain rfl := tag_inj e
    exact ⟨_,nat_omega n,_,nat_omega i,rfl,(starts_iff b i w).mpr h,_,natural b (n+i),
      (binary_iff _ _ _ _).mpr rfl,_,p a ha w,(pulled_iff b r ha w (f a ha w) _).mpr rfl,
      (price n i).mpr u⟩
  · rintro ⟨u,hu,v,hv,rfl,t,k,_,e,y,_,d,j⟩
    obtain ⟨n,rfl⟩ := omega_elim hu
    obtain ⟨i,rfl⟩ := omega_elim hv
    obtain rfl := (binary_iff _ _ _ _).mp e
    obtain rfl := (pulled_iff b r ha w (f a ha w) _).mp d
    exact ⟨n,i,rfl,w,rfl,(starts_iff b i w).mp t,(price n i).mp j⟩

theorem codes : ∀ᶠ M in finiteZFC, Codes M := by
  filter_upwards [regular,candidates,Cylinder.cylinder,convert_matrix,row_image]
    with M r c w v t
  exact ⟨r,c,w,v,t⟩

theorem finite_codes : ∃ L : List Instance, Sentences.Closed (Sentences.theory L) ∧
    ∀ M : Z, M.IsTransitive → Sentences.Satisfies M (Sentences.theory L) →
      Arithmetic M ∧ Codes M ∧ ∀ a : Code, a.raw ∈ M →
        Price.mass M a = fairHaar a.denote := by
  apply Sentences.finite_sentences
  filter_upwards [arithmetic,codes] with M h k
  exact ⟨h,k,fun _ ha => Price.exact_mass k ha⟩

end IU1083.FO
