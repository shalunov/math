module
public import JointGroupsSequenceExact
public import JointGroupsDivisibleExtendExact

@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

variable {L R D : Type u} [AddCommGroup L] [AddCommGroup R] [AddCommGroup D]

abbrev StageForms := ℕ → L →+ R →+ D

def seqRawRight (b : StageForms (L:=L) (R:=R) (D:=D)) (l : ℕ → L) :
    (ℕ → R) →+ SequenceQuotient D :=
  sequenceMk.comp {
    toFun := fun r n => b n (l n) (r n)
    map_zero' := funext (fun _ => map_zero _)
    map_add' := fun _ _ => funext (fun _ => map_add _ _ _) }

def seqRight (b : StageForms (L:=L) (R:=R) (D:=D)) (l : ℕ → L) :
    SequenceQuotient R →+ SequenceQuotient D :=
  QuotientAddGroup.lift (eventuallyZero R) (seqRawRight b l) (fun r hr => by
    obtain ⟨N,hN⟩ := hr
    apply AddMonoidHom.mem_ker.mpr
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨N,fun n hn => by change b n (l n) (r n) = 0; rw [hN n hn,map_zero]⟩)

theorem seqRight_of (b : StageForms (L:=L) (R:=R) (D:=D)) (l : ℕ → L) (r : ℕ → R) :
    seqRight b l (sequenceMk r) = sequenceMk (fun n => b n (l n) (r n)) :=
  QuotientAddGroup.lift_mk _ _ _

def seqLeft (b : StageForms (L:=L) (R:=R) (D:=D)) :
    (ℕ → L) →+ SequenceQuotient R →+ SequenceQuotient D where
  toFun := seqRight b
  map_zero' := by
    apply AddMonoidHom.ext
    intro r
    obtain ⟨z,rfl⟩ := sequenceMk_surjective r
    change seqRight b 0 (sequenceMk z) = 0
    rw [seqRight_of]
    change sequenceMk (fun n => b n 0 (z n)) = 0
    simp only [map_zero, AddMonoidHom.zero_apply]
    exact map_zero (sequenceMk : (ℕ → D) →+ SequenceQuotient D)
  map_add' := by
    intro x y
    apply AddMonoidHom.ext
    intro r
    obtain ⟨z,rfl⟩ := sequenceMk_surjective r
    change seqRight b (x+y) (sequenceMk z) =
      seqRight b x (sequenceMk z) + seqRight b y (sequenceMk z)
    rw [seqRight_of,seqRight_of,seqRight_of,← map_add]
    congr 1
    funext n
    change b n (x n + y n) (z n) = b n (x n) (z n) + b n (y n) (z n)
    rw [map_add]
    rfl

def sequenceForm (b : StageForms (L:=L) (R:=R) (D:=D)) :
    SequenceQuotient L →+ SequenceQuotient R →+ SequenceQuotient D :=
  QuotientAddGroup.lift (eventuallyZero L) (seqLeft b) (fun l hl => by
    obtain ⟨N,hN⟩ := hl
    apply AddMonoidHom.mem_ker.mpr
    apply AddMonoidHom.ext
    intro r
    obtain ⟨r,rfl⟩ := sequenceMk_surjective r
    change seqRight b l (sequenceMk r) = 0
    rw [seqRight_of]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨N,fun n hn => by change b n (l n) (r n) = 0; rw [hN n hn,map_zero]; rfl⟩)

theorem sequenceForm_of (b : StageForms (L:=L) (R:=R) (D:=D)) (l : ℕ → L) (r : ℕ → R) :
    sequenceForm b (sequenceMk l) (sequenceMk r) =
      sequenceMk (fun n => b n (l n) (r n)) :=
  by
    change QuotientAddGroup.lift (eventuallyZero L) (seqLeft b) _ (l : SequenceQuotient L) _ = _
    rw [QuotientAddGroup.lift_mk]
    exact seqRight_of b l r

def diagonalRetraction (D : Type u) [AddCommGroup D] [DivisibleBy D ℤ] :
    SequenceQuotient D →+ D :=
  (divisible_additive_extension (sequenceDiagonal D) (sequenceDiagonal_injective D)
    (AddMonoidHom.id D)).choose

theorem diagonalRetraction_of (D : Type u) [AddCommGroup D] [DivisibleBy D ℤ] (x : D) :
    diagonalRetraction D (sequenceDiagonal D x) = x :=
  (divisible_additive_extension (sequenceDiagonal D) (sequenceDiagonal_injective D)
    (AddMonoidHom.id D)).choose_spec x

def retractedForm [DivisibleBy D ℤ] (b : StageForms (L:=L) (R:=R) (D:=D)) :
    SequenceQuotient L →+ SequenceQuotient R →+ D where
  toFun x := (diagonalRetraction D).comp (sequenceForm b x)
  map_zero' := by ext y; simp
  map_add' := by intro x z; ext y; simp

theorem retractedForm_recovers [DivisibleBy D ℤ] (b : StageForms (L:=L) (R:=R) (D:=D))
    (l : ℕ → L) (r : ℕ → R) (d : D)
    (h : ∃ N : ℕ, ∀ n ≥ N, b n (l n) (r n) = d) :
    retractedForm b (sequenceMk l) (sequenceMk r) = d := by
  change diagonalRetraction D (sequenceForm b (sequenceMk l) (sequenceMk r)) = d
  rw [sequenceForm_of,show sequenceMk (fun n => b n (l n) (r n)) = sequenceDiagonal D d from
    (sequenceMk_eq_iff _ _).mpr h, diagonalRetraction_of]

#print axioms sequenceForm_of
#print axioms retractedForm_recovers
end
end IU.Root.Ch17.JointGroups
