import BTStage

/-! Reconstruct the two local algebras on the linear ranges. Saturated
deletions give deletions of the actual real labels, including repetitions. -/
namespace Blocks.Stage
variable {k D : Type} [Field k] [AddCommGroup D] [Module k D]
    {lie : Bool} {T : Set (Term k × Term k)} {m n : ℕ} {F : Stage k m}
    {v : Fin m → ℝ} {f p : F.E.V →ₗ[k] D}

theorem Fits.labels (fit : F.Fits n v f p) :
    ∃ a : ℝ × ℕ → f.range, (∀ j, j.1 ∉ Set.range v → a j = 0) ∧
      ∀ j, a (v j.1,j.2) = f.rangeRestrict (F.g j) := by
  classical
  let a : ℝ × ℕ → f.range := fun j =>
    if hj : j.1 ∈ Set.range v then f.rangeRestrict (F.g (hj.choose,j.2)) else 0
  refine ⟨a,fun _ h => dite_eq_right h,?_⟩
  rintro ⟨i,l⟩
  have hi : v i ∈ Set.range v := Set.mem_range_self _
  unfold a
  rw [dite_eq_left hi]
  exact Subtype.ext (fit.2.2.2.2 _ _ _ hi.choose_spec)

theorem Fits.deletes (fit : F.Fits n v f p)
    (q : p.range →ₗ[k] p.range →ₗ[k] p.range)
    (mul : ∀ x y, p.rangeRestrict (F.E.op x y) = q (p.rangeRestrict x) (p.rangeRestrict y))
    (a : ℝ × ℕ → p.range) (out : ∀ j, j.1 ∉ Set.range v → a j = 0)
    (read : ∀ j, a (v j.1,j.2) = p.rangeRestrict (F.g j)) :
    Width.BlockDeletes q a Prod.fst := by
  intro b
  let s := {i | v i ≠ b}
  have sat : Saturated v s := fun _ _ h hi hj => hi (h.trans hj)
  let d := retain F.gen F.del s
  have hk (x) (hx : p.rangeRestrict x = 0) : (p.rangeRestrict.comp d) x = 0 :=
    (into_range_zero p _).mpr (fit.2.2.2.1 s sat x ((into_range_zero p _).mp hx))
  obtain ⟨u,hu⟩ := descend_linear _ (into_range_onto p) _ hk
  have act (j : Fin m × ℕ) : u (a (v j.1,j.2)) = p.rangeRestrict (d (F.g j)) := by
    rw [read j,hu]
    rfl
  refine ⟨u,?_,?_,?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := into_range_onto p x
    obtain ⟨y,rfl⟩ := into_range_onto p y
    rw [← mul,hu,hu,hu]
    simp only [LinearMap.comp_apply,d,retain_mul,mul]
  · rintro ⟨x,l⟩ hx
    by_cases h : x ∈ Set.range v
    · obtain ⟨i,rfl⟩ := h
      have kill : d (F.g (i,l)) = 0 := retain_kill F.gen F.del s (i,l) (fun hn => hn hx)
      exact (act (i,l)).trans (by rw [kill,map_zero])
    · rw [out _ h,map_zero]
  · rintro ⟨x,l⟩ hx
    by_cases h : x ∈ Set.range v
    · obtain ⟨i,rfl⟩ := h
      have keep : d (F.g (i,l)) = F.g (i,l) := retain_keep F.gen F.del s (i,l) hx
      exact (act (i,l)).trans ((congrArg p.rangeRestrict keep).trans (read (i,l)).symm)
    · rw [out _ h,map_zero]

theorem Fits.realize (fit : F.Fits n v f p) (modl : Models lie T F.E.op) :
    ∃ P : Sheet k D ℝ ℕ, P.Good lie T n ∧ P.region = Set.range v ∧
      ∃ u : F.E.V →ₗ[k] P.U, (∀ x y, u (F.E.op x y) = P.op (u x) (u y)) ∧
        (∀ j, u (F.g j) = P.g (v j.1,j.2)) ∧ ∀ x, P.data (u x) = (f x,p x) := by
  have sub := fit.1
  have ann := fit.2.1
  have nil := fit.2.2.1
  have af (x) (hx : p.rangeRestrict x = 0) (y) :
      f.rangeRestrict (F.E.op x y) = 0 ∧ f.rangeRestrict (F.E.op y x) = 0 := by
    rw [into_range_zero,into_range_zero]
    exact ann x ((into_range_zero _ _).mp hx) y
  have le (x) (hx : f.rangeRestrict x = 0) : p.rangeRestrict x = 0 :=
    (into_range_zero _ _).mpr (sub x ((into_range_zero _ _).mp hx))
  obtain ⟨op,mul⟩ := descend_prod F.E.op _ (into_range_onto f) (fun x hx => af x (le x hx))
  obtain ⟨q,mq⟩ := descend_prod F.E.op _ (into_range_onto p)
    (fun x hx y => ⟨le _ (af x hx y).1,le _ (af x hx y).2⟩)
  obtain ⟨π,hπ⟩ := descend_linear _ (into_range_onto f) _ le
  obtain ⟨a,out,read⟩ := fit.labels
  have gen : Width.AlgGenerates op a := by
    intro C z seed add smul prod
    refine generates_image F.gen _ mul (into_range_onto f) C z ?_ add smul prod
    intro j
    change C (f.rangeRestrict (F.g j))
    exact (read j) ▸ seed (v j.1,j.2)
  let P : Sheet k D ℝ ℕ := ⟨f.range,op,a,Set.range v,p.range.subtype.comp π⟩
  refine ⟨P,?_,rfl,f.rangeRestrict,mul,fun j => (read j).symm,?_⟩
  · refine ⟨models_of_surjective modl _ mul (into_range_onto f),gen,out,
      ⟨p.range,inferInstance,inferInstance,q⟩,π,?_,?_,?_,?_,?_,?_⟩
    · intro y
      obtain ⟨x,rfl⟩ := into_range_onto p y
      exact ⟨_,hπ x⟩
    · intro x y
      obtain ⟨x,rfl⟩ := into_range_onto f x
      obtain ⟨y,rfl⟩ := into_range_onto f y
      change π (op _ _) = q (π _) (π _)
      rw [← mul,hπ,hπ,hπ,mq]
    · intro x hx y
      obtain ⟨x,rfl⟩ := into_range_onto f x
      obtain ⟨y,rfl⟩ := into_range_onto f y
      rw [LinearMap.mem_ker,hπ] at hx
      change op _ _ = 0 ∧ op _ _ = 0
      rw [← mul,← mul]
      exact af _ hx _
    · intro w
      choose t ht using fun i => into_range_onto p (w i)
      have eq : p.rangeRestrict ∘ t = w := funext ht
      change word q n w = 0
      rw [← eq,← map_word _ mq,into_range_zero,nil]
    · apply fit.deletes q mq
      · intro j hj
        change π (a j) = 0
        rw [out j hj,map_zero]
      · intro j
        change π (a _) = _
        rw [read j,hπ]
    · intro x
      exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  · intro x
    exact Prod.ext rfl (congrArg Subtype.val (hπ x))

end Blocks.Stage
