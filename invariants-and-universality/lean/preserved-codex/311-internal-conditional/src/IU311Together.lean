import IU311Sections
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

variable {a b d U x y n t g layout A X G : M.obj}

theorem values_array (hx : ArrayOn M a x) (i : M.obj) (hi : M.mem i a) :
    M.mem (read M x i) (Values M x) :=
  (mem_values _ _).mpr ⟨hx.2 _ hi,i,(hx.1 _).mpr ⟨i,hi,rfl⟩⟩

theorem finite_values (ha : Small M a) (hx : ArrayOn M a x) :
    Small M (Values M x) := by
  apply ha.image (f:=read M x) (by obj311)
  intro y
  rw [mem_values]
  constructor
  · rintro ⟨_,i,hi⟩
    obtain ⟨j,hj,e⟩ := (hx.1 _).mp hi
    exact ⟨_,hj,(op_inj e).2.symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨hx.2 _ hi,i,(hx.1 _).mpr ⟨i,hi,rfl⟩⟩

/-- X and G are internal graphs indexed by the same finite set A.
An assignment can repeat with different test indices. -/
theorem together (hg : Bank M g) (ht : Vector M n t)
    (h : Split M d a b) (hs : Occupied M n t b layout)
    (ha : Small M a) (hA : Small M A)
    (hx : ∀ i, M.mem i A → ArrayOn M a (read M X i))
    (ho : ∀ i, M.mem i A →
      OpenRel M b M.empty (tailSet M d a b (read M X i) (read M G i)) ∧
      DenseRel M b M.empty (tailSet M d a b (read M X i) (read M G i))) :
    ∃ s f, Small M s ∧ M.sub s b ∧ ArrayOn M s f ∧ Injects M s f ∧
      (∀ j, M.mem j s → Col M n (act M (build M g) n t) (read M f j) (read M layout j)) ∧
      (∀ i, M.mem i A → ∀ j, M.mem j s → ∀ k, M.mem k a → read M f j ≠ read M (read M X i) k) ∧
      ∀ y, Fits M b f y → ∀ i, M.mem i A → ArrayOn M d (glue M d a (read M X i) y) ∧ M.mem (glue M d a (read M X i) y) (read M G i) := by
  let T := fun i => tailSet M d a b (read M X i) (read M G i)
  have vt : V (base M) T := by unfold T; apply vTail <;> obj311
  obtain ⟨C,hC⟩ := IU823FO.replace A vt
  have hcf := hA.image vt (b:=C) (fun y => (hC y).trans
    (exists_congr fun _ => and_congr_right fun _ => eq_comm))
  have incl (U) (hU : M.mem U C) : OpenRel M b M.empty U ∧ DenseRel M b M.empty U := by
    obtain ⟨i,hi,rfl⟩ := (hC U).mp hU
    exact ho _ hi
  let Y := fun i => Values M (read M X i)
  have vy : V (base M) Y := by unfold Y Values Sets.atPair; obj311
  obtain ⟨B,hB⟩ := IU823FO.replace A vy
  have hbf := hA.image vy (b:=B) (fun y => (hB y).trans
    (exists_congr fun _ => and_congr_right fun _ => eq_comm))
  have ban := hbf.flatten (by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := (hB r).mp hr
    exact finite_values ha (hx _ hi))
  obtain ⟨s,f,hsmall,sb,fill,pass⟩ := fill_sections hg ht hs ban hcf incl
  refine ⟨s,f,hsmall,sb,fill.1,fill.2.1,fun j hj => (fill.2.2 j hj).1,?_,?_⟩
  · intro i hi j hj k hk e
    apply (fill.2.2 j hj).2
    rw [e]
    exact (M.union_spec _ _).mpr ⟨Y i,(hB _).mpr ⟨_,hi,rfl⟩,values_array (hx _ hi) k hk⟩
  · intro y hy i hi
    refine ⟨(h.fits (hx _ hi) hy.1).1,?_⟩
    exact (tail_iff hy.1 _ _ _ _).mp (pass y hy _ ((hC _).mpr ⟨i,hi,rfl⟩))

end IU311Internal
