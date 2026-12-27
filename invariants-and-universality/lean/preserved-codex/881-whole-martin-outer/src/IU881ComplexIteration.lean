import IU881ComplexCodes
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

def Update (M : Model.{u}) (s : M.obj → N M → FC M → FC M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj} {i : Γ → N M} {w : Γ → FC M},
    V A f → Num A i → CV A w → CV A (fun a => s (f a) (i a) (w a))

variable {s : M.obj → N M → FC M → FC M} {r : Γ → FC M}

def Path (s : M.obj → N M → FC M → FC M) (U : M.obj) (w : FC M) (n : N M) (T : M.obj) :=
  entry M T 0 = w ∧ ∀ i : N M, i < n → entry M T (S i) = s U i (entry M T i)

theorem pathD (d : Update M s) (p : V A f) (h : CV A r) (i' : Num A i) (v : V A g) :
    D A (fun a => Path s (f a) (r a) (i a) (g a)) := by
  apply D.and ((entryV v (Num.const _)).eq h)
  apply D.allN
  let k := Num.norm (V.last A)
  exact (k.lt i'.up).imp ((entryV v.up k.s).eq (d p.up k (entryV v.up k)))

theorem path_exists (d : Update M s) (X : M.obj) (w : FC M) (n : N M) :
    ∃ T, Path s X w n T := by
  apply D.ind (r:=fun n => ∃ T, Path s X w n T) _ _ _ n
  · exact D.ex (pathD d (V.const _) (CV.const _) (Num.norm (V.root M)).up (V.last _))
  · obtain ⟨T,h⟩ := fc_table (u:=fun _ => w) (CV.const _)
    exact ⟨T,h _,fun i l => (lt0 i l).elim⟩
  rintro k ⟨T,b,t⟩
  let y := s X k (entry M T k)
  obtain ⟨U,h⟩ := fc_table (u:=fun i => if i = S k then y else entry M T i)
    (CV.ite ((Num.norm (V.root M)).eq (Num.const _)) (CV.const _) (entryV (V.const _) (Num.norm (V.root M))))
  refine ⟨U,?_,fun i g => ?_⟩
  · rw [h,ite_eq_right (Ne.symm (sn k)),b]
  rw [h,h,ite_eq_right (ne_of_lt g)]
  rcases ltS.mp g with rfl|u
  · rw [ite_eq_left rfl]
  rw [ite_eq_right (ne_of_lt (ss.mpr u)),t _ u]

theorem path_unique {x : FC M} (b : Path s X x n T) (t : Path s X x k U)
    (a : N M) (l : a ≤ n) (e : a ≤ k) : entry M T a = entry M U a := by
  apply D.ind (r:=fun a => a ≤ n → a ≤ k → entry M T a = entry M U a) _
    (fun _ _ => b.1.trans t.1.symm) _ a l e
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp ((i.le (Num.const _)).imp
      ((entryV (V.const T) i).eq (entryV (V.const U) i)))
  intro i ih p q
  have g := Sle.mp p
  have h := Sle.mp q
  rw [b.2 _ g,t.2 _ h,ih (.inr g) (.inr h)]

def runAt (s : M.obj → N M → FC M → FC M) (U : M.obj) (w : FC M) (n : N M) :=
  asFC M (pick M.empty (fun y => ∃ T, Path s U w n T ∧ y = (entry M T n).code))

theorem runV (d : Update M s) (p : V A f) (h : CV A r) (b : Num A i) :
    CV A (fun a => runAt s (f a) (r a) (i a)) := by
  unfold runAt
  apply asFC_V
  apply V.pick (V.const _)
  apply D.ex
  exact D.and (pathD d p.up.up h.up.up b.up.up (V.last _))
    ((V.last A).up.eq (entryV (V.last _) b.up.up))

theorem run_path {w : FC M} (t : Path s X w n T) : runAt s X w n = entry M T n := by
  have e : pick M.empty (fun y => ∃ U, Path s X w n U ∧ y = (entry M U n).code) =
      (entry M T n).code := by
    apply pick_spec ⟨T,t,rfl⟩
    rintro _ ⟨U,h,rfl⟩
    exact congrArg FC.code (path_unique h t _ (.inl rfl) (.inl rfl))
  rw [runAt,e,asFC_code]

theorem run_zero (d : Update M s) (X : M.obj) (w : FC M) : runAt s X w 0 = w := by
  obtain ⟨T,h⟩ := path_exists d X w 0
  exact (run_path h).trans h.1

theorem run_next (d : Update M s) (X : M.obj) (w : FC M) (n : N M) :
    runAt s X w (S n) = s X n (runAt s X w n) := by
  obtain ⟨T,h⟩ := path_exists d X w (S n)
  have e : Path s X w n T := ⟨h.1,fun i v => h.2 i (ltS.mpr (.inr v))⟩
  rw [run_path h,h.2 _ (next _),run_path e]
end IU881.Freeze.Block.Fourier
