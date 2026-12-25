import BWords
import BK

namespace Blocks.System
variable {k D I : Type} [Field k] [AddCommGroup D] [Module k D]
  {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ}
  {P : I → Sheet k D ℝ ℕ} (A : System P lie T n) {m l : ℕ}

theorem params_of_finite (s : Set ℝ) (hs : s.Finite) : ∃ m, ∃ v : Params m, Set.range v = s := by
  let _ := hs.fintype
  let e := (Fintype.equivFin s).symm
  refine ⟨_,fun i => (e i).val,Set.ext fun x => ⟨?_,?_⟩⟩
  · rintro ⟨i,rfl⟩
    exact (e i).property
  · intro hx
    obtain ⟨i,h⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val h⟩

theorem append_measurable :
    Measurable (fun p : Params m × Params l => Fin.append p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.addCases with
  | left j => simp only [Fin.append_left]; exact (measurable_pi_apply j).comp measurable_fst
  | right j => simp only [Fin.append_right]; exact (measurable_pi_apply j).comp measurable_snd

theorem append_words (x : A.Words m) (y : A.Words l) :
    ∃ a b : A.Words (m+l), ∀ v : Params m, ∀ w : Params l,
      A.atV (Fin.append v w) a = A.atV v x ∧ A.atV (Fin.append v w) b = A.atV w y := by
  obtain ⟨a,ha⟩ := A.renameW (Fin.castAdd l) x
  obtain ⟨b,hb⟩ := A.renameW (Fin.natAdd m) y
  refine ⟨a,b,fun v w => ?_⟩
  rw [ha,hb,show Fin.append v w ∘ Fin.castAdd l = v from funext (Fin.append_left v w),
    show Fin.append v w ∘ Fin.natAdd m = w from funext (Fin.append_right v w)]
  exact ⟨rfl,rfl⟩

theorem eval_onto (x : A.E.V) : ∃ m, ∃ v : Params m, ∃ z : A.Words m, A.atV v z = x := by
  refine A.gen (fun y => ∃ m, ∃ v : Params m, ∃ z : A.Words m, A.atV v z = y)
    ⟨0,fun _ => 0,0,map_zero _⟩ ?_ ?_ ?_ ?_ x
  · exact fun j => ⟨1,fun _ => j.1,A.varW 1 (0,j.2),rfl⟩
  · rintro _ _ ⟨m,v,x,rfl⟩ ⟨l,w,y,rfl⟩
    obtain ⟨a,b,h⟩ := A.append_words x y
    exact ⟨_,Fin.append v w,a+b,by rw [map_add,(h v w).1,(h v w).2]⟩
  · rintro r _ ⟨m,v,x,rfl⟩
    exact ⟨m,v,r • x,map_smul _ r x⟩
  · rintro _ _ ⟨m,v,x,rfl⟩ ⟨l,w,y,rfl⟩
    obtain ⟨a,b,h⟩ := A.append_words x y
    exact ⟨_,Fin.append v w,A.vmul _ a b,by rw [atV_mul,(h v w).1,(h v w).2]⟩

noncomputable def valQ (v : Params m) (x : A.Words m) : A.E.V ⧸ A.K :=
  A.K.mkQ (A.atV v x)

theorem recode (v : Params m) (x : A.Words m) (w : Params l) (h : Set.range v ⊆ Set.range w) :
    ∃ y : A.Words l, A.valQ v x = A.valQ w y := by
  obtain ⟨y,hy⟩ := A.projectW (Set.range v) v w (Set.inter_subset_left.trans h) x
  exact ⟨y,congrArg A.K.mkQ ((A.supported v x).symm.trans hy.symm)⟩

theorem inter (v : Params m) (x : A.Words m) (w : Params l) (y : A.Words l)
    (h : A.valQ v x = A.valQ w y) :
    ∃ r, ∃ u : Params r, ∃ z : A.Words r,
      A.valQ u z = A.valQ v x ∧ Set.range u ⊆ Set.range v ∩ Set.range w := by
  obtain ⟨r,u,hu⟩ := params_of_finite _ ((Set.finite_range v).inter_of_left (Set.range w))
  obtain ⟨z,hz⟩ := A.projectW (Set.range w) v u hu.ge x
  let d := retain A.gen A.del (Set.range w)
  let f := A.K.mapQ A.K d (fun a ha => A.invariant _ a ha)
  refine ⟨r,u,z,?_,hu.le⟩
  calc
    A.valQ u z = f (A.valQ v x) := congrArg A.K.mkQ hz
    _ = f (A.valQ w y) := congrArg f h
    _ = A.valQ w y := congrArg A.K.mkQ (A.supported w y)
    _ = A.valQ v x := h.symm

end Blocks.System
