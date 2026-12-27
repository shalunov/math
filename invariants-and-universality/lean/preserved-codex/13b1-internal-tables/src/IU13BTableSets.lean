import IU13BImages

/-! The three original sets. All ranges are taken inside the given
ground by membership-language Separation and Replacement. -/
noncomputable section
namespace IU13B.Arith
open IUActualGroundForcing IU13B.First.Ground ZFSet
variable {s : Ground} {X : Type 1} {Γ : Env s X}

open IU13B.Tables IU13B.Numeric Primrec
variable (s : Ground) (sep : Separates s.M) (rep : Replaces s.M)
include sep rep

theorem lengths_mem : lengths ∈ s.M := by
  apply image s sep rep valid_PR ((widths s len_PR).pair (digits s Primrec.id))
  intro z
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := mem_range.mp h
    exact ⟨number t,valid_number t,by rw [len_number]; rfl⟩
  · rintro ⟨n,k,rfl⟩
    obtain ⟨t,rfl⟩ := (valid_iff n).mp k
    rw [len_number]
    exact mem_range.mpr ⟨t,rfl⟩

theorem prefixes_mem : prefixes ∈ s.M := by
  have i := fst.comp unpair
  have j := snd.comp unpair
  apply image s sep rep ((valid_PR.comp i).and ((valid_PR.comp j).and (longer_PR.comp i j)))
    ((digits s i).pair (digits s j))
  intro z
  constructor
  · intro h
    obtain ⟨⟨⟨a,b⟩,u⟩,rfl⟩ := mem_range.mp h
    refine ⟨Nat.pair (number a) (number b),?_⟩
    simp only [Nat.unpair_pair]
    exact ⟨⟨valid_number a,valid_number b,(longer_iff a b).mpr u⟩,rfl⟩
  · rintro ⟨n,⟨u,v,l⟩,rfl⟩
    obtain ⟨a,ea⟩ := (valid_iff _).mp u
    obtain ⟨b,eb⟩ := (valid_iff _).mp v
    rw [← ea,← eb] at l ⊢
    exact mem_range.mpr ⟨⟨(a,b),(longer_iff a b).mp l⟩,rfl⟩

omit sep rep in
def build (a : Args) :=
  pair (pair (digit a.1.1) (digit a.1.2))
    (pair (pair (Internal.width (span a.1.1)) (tape (sample a.2.1)))
      (pair (Internal.width (len a.1.1)) (tape (sample a.2.2))))

omit sep rep in
theorem build_value : Value s (fun n => build (Numeric.split n)) := by
  have i := fst.comp (fst.comp split_PR)
  have j := snd.comp (fst.comp split_PR)
  have x := fst.comp (snd.comp split_PR)
  have y := snd.comp (snd.comp split_PR)
  exact ((digits s i).pair (digits s j)).pair
    (((widths s (span_PR.comp i)).pair (samples s x)).pair
      ((widths s (len_PR.comp i)).pair (samples s y)))

omit sep rep in
theorem build_iff (z : Z) : z ∈ grid ↔ ∃ a, Accept a ∧ build a = z := by
  constructor
  · intro h
    obtain ⟨⟨⟨⟨u,v⟩,x,y⟩,p,q,k⟩,rfl⟩ := mem_range.mp h
    refine ⟨((number u,number v),x,y),?_⟩
    simp only [Accept,build,span_number,len_number,agrees_iff]
    exact ⟨⟨valid_number _,valid_number _,p,q,k⟩,rfl⟩
  · rintro ⟨⟨⟨i,j⟩,x,y⟩,⟨u,v,p,q,k⟩,rfl⟩
    obtain ⟨a,ha⟩ := (valid_iff i).mp u
    obtain ⟨b,hb⟩ := (valid_iff j).mp v
    subst i j
    simp only [build,span_number,len_number,agrees_iff] at p q k ⊢
    exact mem_range.mpr ⟨⟨((a,b),x,y),p,q,k⟩,rfl⟩

theorem grid_mem : grid ∈ s.M := by
  apply image s sep rep (accepts_PR.comp split_PR) (build_value s)
  intro z
  rw [build_iff]
  constructor
  · rintro ⟨a,h,k⟩
    obtain ⟨n,rfl⟩ := split_surj a
    exact ⟨n,h,k⟩
  · exact fun ⟨_,h,k⟩ => ⟨_,h,k⟩

theorem all_tables : lengths ∈ s.M ∧ prefixes ∈ s.M ∧ grid ∈ s.M :=
  ⟨lengths_mem s sep rep,prefixes_mem s sep rep,grid_mem s sep rep⟩

end IU13B.Arith
