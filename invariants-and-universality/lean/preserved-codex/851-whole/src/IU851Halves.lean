import IU851Sizes
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


def dark (n : N M) := Cut M (C M) (fun x => ∀ i : N M, i < n → ¬ M.mem i.v x)

theorem dark_spec (n : N M) (x : M.obj) :
    M.mem x (dark n) ↔ M.mem x (C M) ∧ ∀ i : N M, i < n → ¬ M.mem i.v x := by
  apply cut_spec
  apply D.allN
  have i := Num.norm (V.last (base M))
  exact (i.lt (Num.const n)).imp (i.v.mem (V.root M).up).neg

theorem varyDark {Γ : Type u} {A : Ctx M Γ} {n : Γ → N M} (h : Num A n) :
    V A (fun t => dark (n t)) := by
  apply V.spec (r:=fun t E => ∀ x, M.mem x E ↔ M.mem x (C M) ∧
    ∀ i : N M, i < n t → ¬ M.mem i.v x)
  · apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.and ((V.last _).mem (V.const _))
    apply D.allN
    have i := Num.norm (V.last A.up.up)
    exact (i.lt h.up.up.up).imp (i.v.mem (V.last A.up).up).neg
  intro t E
  exact ⟨fun e => M.ext _ _ fun x => (e x).trans (dark_spec _ _).symm,
    by rintro rfl; exact dark_spec _⟩

theorem dark_cyl (n : N M) : Cylinder M n M.empty (dark n) := by
  intro x
  simp only [dark_spec,M.empty_spec,iff_false]

theorem dark_zero (M : Model.{u}) : dark (0 : N M) = C M :=
  M.ext _ _ fun _ => (dark_spec _ _).trans (and_iff_left (fun i l => (lt0 i l).elim))

theorem cyl_event {n : N M} {s A : M.obj} (hs : M.sub s n.v) (a : Cylinder M n s A) :
    Borel M A := ⟨fun x h => ((a x).mp h).1,fun _ d => d.basic n _ _ hs a⟩

theorem dark_event (n : N M) : Borel M (dark n) := cyl_event (empty_sub _) (dark_cyl n)

def SymmetricCyl (M : Model.{u}) (v : M.obj → M.obj) :=
  ∀ n : N M, ∀ s A, M.sub s n.v → Cylinder M n s A → v A = v (dark n)

theorem dark_halves {v : M.obj → M.obj} (p : Regular M v) (h : SymmetricCyl M v) (n : N M) :
    IU845.CutSum M.omega (v (dark (S n))) (v (dark (S n))) (v (dark n)) := by
  let s := M.pair n.v n.v
  have sing (i : N M) : M.mem i.v s ↔ i = n :=
    (M.pair_spec _ _ _).trans (or_self_iff.trans ⟨N.ext,fun e => congrArg N.v e⟩)
  have hs : M.sub s (S n).v := fun x e => (succ845 _ _).mpr
    (.inr (or_self_iff.mp ((M.pair_spec _ _ x).mp e)))
  obtain ⟨A,u⟩ := (host M).cylinder (C M) (S n).v s
  have a := (cylinder (S n) s A).mp u
  have l : n < S n := ltS.mpr (.inl rfl)
  have d : ∀ x, M.mem x (dark (S n)) → ¬ M.mem x A :=
    fun x e f => ((dark_spec _ _).mp e).2 n l (((a x).mp f).2 n l |>.mpr ((sing n).mpr rfl))
  have eq : cup M (dark (S n)) A = dark n := by
    apply M.ext
    intro x
    rw [mem_cup,dark_spec,a x,dark_spec]
    constructor
    · rintro (⟨c,t⟩|⟨c,t⟩)
      · exact ⟨c,fun i b => t i (ltS.mpr (.inr b))⟩
      · refine ⟨c,fun i b y => ?_⟩
        have e := (sing i).mp ((t i (ltS.mpr (.inr b))).mp y)
        exact ir n (e ▸ b)
    rintro ⟨c,t⟩
    by_cases y : M.mem n.v x
    · refine .inr ⟨c,fun i b => ?_⟩
      rw [sing]
      rcases ltS.mp b with rfl|r
      · exact iff_of_true y rfl
      · exact iff_of_false (t i r) (fun e => ir n (e ▸ r))
    · exact .inl ⟨c,fun i b => (ltS.mp b).elim (fun e => e.symm ▸ y) (t i)⟩
  have r := p.add _ _ (dark_event _) (cyl_event hs a) d
  rwa [eq,h _ _ _ hs a] at r

theorem double_iff {b a : M.obj} (g : IU845.Good (basis M) b)
    (s : IU845.CutSum M.omega b b a) (x : Rat845 M) :
    IU845.Has b x ↔ IU845.Has a (x+x) := by
  by_cases z : IU845.EmptySet b
  · have e : b = a := by
      rcases s with h|h|h
      · exact h.2
      · exact h.2
      · exact (h.1 z).elim
    subst a
    exact iff_of_false (fun ⟨p,h,_⟩ => z p h) (fun ⟨p,h,_⟩ => z p h)
  have h := IU845.CutSum.sumAt s g g z z
  refine ⟨fun e => h.combine g e e,fun e => ?_⟩
  obtain ⟨r,t,i,j,k⟩ := (h _).mp e
  by_cases a : x ≤ r
  · exact g.down i a
  exact g.down j (le_of_not_ge fun m => (not_lt_of_ge (add_le_add (le_of_not_ge a) m)) k)

end IU851.Join
