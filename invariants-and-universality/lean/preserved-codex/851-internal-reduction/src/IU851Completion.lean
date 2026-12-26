import IU851Borel
open IU16410 IU823FO
noncomputable section
namespace IU851
universe u
variable {M : Model.{u}}
open Classical

theorem split_add {μ A B : M.obj} (m : BorelProb M μ) (a : Borel M A)
    (b : Borel M B) (sub : M.sub A B) :
    Adds M (read M μ A) (read M μ (compl M B A)) (read M μ B) := by
  have e : cup M A (compl M B A) = B := by
    apply M.ext
    intro x
    rw [mem_cup,mem_compl]
    constructor
    · intro h
      exact h.elim (sub x) And.left
    · intro h
      by_cases i : M.mem x A
      · exact .inl i
      · exact .inr ⟨h,i⟩
  have h := m.add A _ a (borel_diff b a)
    (fun x hx k => ((mem_compl _ _ x).mp k).2 hx)
  rwa [e] at h

theorem null_subset {μ A B : M.obj} (m : BorelProb M μ) (a : Borel M A)
    (b : Borel M B) (sub : M.sub A B) (z : read M μ B = M.empty) :
    read M μ A = M.empty := by
  have h := split_add m a b sub
  rw [z] at h
  exact add_to_zero (m.values A a) (m.values _ (borel_diff b a)) h

theorem same_off_null {μ A B E : M.obj} (m : BorelProb M μ)
    (a : Borel M A) (b : Borel M B) (e : Borel M E)
    (ne : read M μ E = M.empty) (sub : M.sub A B)
    (diff : M.sub (compl M B A) E) : read M μ B = read M μ A :=
  plus_zero_unique (split_add m a b sub) (null_subset m (borel_diff b a) e diff ne)

/-- An internal Borel sandwich with an explicitly null gap. -/
def Sandwich (M : Model.{u}) (μ A z : M.obj) :=
  ∃ L U, Borel M L ∧ Borel M U ∧ M.sub L A ∧ M.sub A U ∧
    read M μ (compl M U L) = M.empty ∧ read M μ L = z ∧ read M μ U = z

theorem completion_iff_sandwich {μ A z : M.obj} (m : BorelProb M μ) :
    CompletedAt M μ A z ↔ Sandwich M μ A z := by
  constructor
  · rintro ⟨ca,B,b,⟨E,e,ne,h⟩,v⟩
    let L := compl M B E
    let U := cup M B E
    have bl : Borel M L := borel_diff b e
    have bu : Borel M U := borel_union b e
    have la : M.sub L A := by
      intro x hx
      obtain ⟨i,j⟩ := (mem_compl B E x).mp hx
      exact (h x (b.1 x i) j).mpr i
    have au : M.sub A U := by
      intro x hx
      apply (mem_cup _ _ _).mpr
      by_cases g : M.mem x E
      · exact .inr g
      · exact .inl ((h x (ca x hx) g).mp hx)
    have lb : M.sub L B := fun x hx => ((mem_compl B E x).mp hx).1
    have bu' : M.sub B U := fun x hx => (mem_cup B E x).mpr (.inl hx)
    have gap : M.sub (compl M U L) E := by
      intro x hx
      obtain ⟨i,j⟩ := (mem_compl U L x).mp hx
      exact ((mem_cup B E x).mp i).elim
        (fun p => Classical.byContradiction fun q => j ((mem_compl B E x).mpr ⟨p,q⟩)) id
    have low : read M μ B = read M μ L := by
      apply same_off_null m bl b e ne lb
      intro x hx
      obtain ⟨i,j⟩ := (mem_compl B L x).mp hx
      exact gap x ((mem_compl U L x).mpr ⟨bu' x i,j⟩)
    have upper := same_off_null m bl bu e ne (fun x hx => au x (la x hx)) gap
    exact ⟨L,U,bl,bu,la,au,null_subset m (borel_diff bu bl) e gap ne,
      low.symm.trans v,upper.trans (low.symm.trans v)⟩
  · rintro ⟨L,U,l,u,la,au,ne,v,_⟩
    refine ⟨fun x hx => u.1 x (au x hx),L,l,⟨_,borel_diff u l,ne,?_⟩,v⟩
    intro x _ nx
    exact ⟨fun a => Classical.byContradiction fun k =>
      nx ((mem_compl U L x).mpr ⟨au x a,k⟩),la x⟩

theorem completed_unique {μ A x y : M.obj} (m : BorelProb M μ)
    (v : CompletedAt M μ A x) (w : CompletedAt M μ A y) : x = y := by
  obtain ⟨L,U,l,u,la,au,n,xl,_⟩ := (completion_iff_sandwich m).mp v
  obtain ⟨B,D,b,d,ba,ad,t,yb,_⟩ := (completion_iff_sandwich m).mp w
  have meetl : read M μ L = read M μ (meet M L B) := by
    apply same_off_null m (borel_meet l b) l (borel_diff d b) t
      (fun z hz => ((mem_meet L B z).mp hz).1)
    intro z hz
    obtain ⟨i,j⟩ := (mem_compl _ _ _).mp hz
    exact (mem_compl D B z).mpr ⟨ad z (la z i),fun k => j ((mem_meet L B z).mpr ⟨i,k⟩)⟩
  have meetb : read M μ B = read M μ (meet M L B) := by
    apply same_off_null m (borel_meet l b) b (borel_diff u l) n
      (fun z hz => ((mem_meet L B z).mp hz).2)
    intro z hz
    obtain ⟨i,j⟩ := (mem_compl _ _ _).mp hz
    exact (mem_compl U L z).mpr ⟨au z (ba z i),fun k => j ((mem_meet L B z).mpr ⟨k,i⟩)⟩
  exact xl.symm.trans (meetl.trans (meetb.symm.trans yb))

#print axioms completion_iff_sandwich
#print axioms completed_unique
end IU851
