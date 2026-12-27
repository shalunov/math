import IUS73Meet
/-! Delete every nonessential row by one internal induction. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

def discarded (E : M.obj) (n p : N M) := IU881.cut M M.omega fun x =>
  n ≤ asN M x ∨ asN M x < p ∧ ¬ M.mem x E

theorem discV (E : M.obj) (n : N M) (u : Num A i) :
    V A fun t => discarded E n (i t) := by
  let j := Num.norm (V.last A)
  exact vcut (V.const _) (((Num.const n).le j).or
    ((j.lt u.up).and ((V.last A).mem (V.const E)).neg))

theorem disc_mem (E : M.obj) (n p j : N M) :
    M.mem j.v (discarded E n p) ↔ n ≤ j ∨ j < p ∧ ¬ M.mem j.v E := by
  let u := Num.norm (V.root M)
  rw [discarded,mem_cut _ (((Num.const n).le u).or
    ((u.lt (Num.const p)).and ((V.root M).mem (V.const E)).neg)),asN_v,and_iff_right j.ok]

theorem not_essential (d : lists M I a) (i : N M) (u : ¬M.mem i.v (essentials I a H)) :
    Fair M (Unchanged I a H i) := by
  by_cases v : M.mem i.v I
  · exact not_not.mp fun q => u ((mem_essentials _ _ _ _).mpr ⟨v,q⟩)
  apply fair_mono (fair_true M)
  intro t _
  unfold Unchanged output
  apply congrArg (read M H)
  apply maps_ext (vector_maps _ _ _) (vector_maps _ _ _)
  intro j e
  let k : N M := ⟨j,lists_sub d j e⟩
  exact ((resample_coordinate a i _ _ (i:=k) e).trans (ite_eq_right
    (fun q => v (by rw [q];exact e)))).symm

theorem row_shrink (ad : AD M) {T U : M.obj} (h : Full I a H (mask T))
    (s : ∀ i : N M, M.mem i.v U → M.mem i.v T) : Full I a H (mask U) := by
  apply shrink ad h
  intro x t
  have e := (mem_cut _ ((Num.norm (V.root M)).lo.v.mem (V.const U)) _).mp t
  exact (mem_cut _ ((Num.norm (V.root M)).lo.v.mem (V.const T)) _).mpr ⟨e.1,s _ e.2⟩

theorem delete_rows (ad : AD M) (d : lists M I a) {n : N M}
    (h : Full I a H (high n)) (p : N M) :
    Full I a H (mask (discarded (essentials I a H) n p)) := by
  let E := essentials I a H
  let F := fun j => discarded E n j
  apply D.ind (r:=fun j => Full I a H (mask (F j))) _ _ _ p
  · exact fullD _ _ _ (maskV (discV _ _ (Num.norm (V.root _))))
  · apply shrink ad h
    intro x t
    have e := (mem_cut _ ((Num.norm (V.root M)).lo.v.mem (V.const (F 0))) _).mp t
    have v := (disc_mem E n 0 _).mp e.2
    exact (mem_cut _ ((Num.const n).le (Num.norm (V.root M)).lo) _).mpr
      ⟨e.1,v.resolve_right (fun u => lt0 _ u.1)⟩
  intro i ih
  by_cases q : i < n ∧ ¬M.mem i.v E
  · let U := IU881.cut M M.omega (fun x => i = asN M x)
    have u (j : N M) : M.mem j.v U ↔ i = j := by
      unfold U; rw [mem_cut _ ((Num.const i).eq (Num.norm (V.root M))),asN_v,and_iff_right j.ok]
    apply meet ih (singleton_full ad u (not_essential d i q.2))
    · intro j
      unfold F
      rw [disc_mem,disc_mem,u,ltS]
      constructor
      · rintro (v|⟨e|e,w⟩)
        · exact .inl (.inl v)
        · exact .inr e.symm
        exact .inl (.inr ⟨e,w⟩)
      rintro ((v|⟨e,w⟩)|rfl)
      · exact .inl v
      · exact .inr ⟨.inr e,w⟩
      exact .inr ⟨refl _,q.2⟩
    intro j l t
    have e := (u j).mp t
    rw [← e] at l
    exact ((disc_mem _ _ _ _).mp l).elim (fun r => nlt r q.1) (fun r => ir _ r.1)
  apply row_shrink ad ih
  intro j
  unfold F
  rw [disc_mem,disc_mem,ltS]
  rintro (v|⟨e|e,w⟩)
  · exact .inl v
  · subst j
    exact .inl ((total n i).resolve_right (fun l => q ⟨l,w⟩))
  exact .inr ⟨e,w⟩
end IU873Support
