import S223Tape
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Slice
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}

def remove (M : Model.{u}) (H K : M.obj) :=
  array M (degreeSpace M) (fun d => diff M (read M H d) K)

theorem remove_at (H K : M.obj) (x : Real M) (d : M.obj) :
    M.mem d (read M (remove M H K) (degree x)) ↔
      M.mem d (read M H (degree x)) ∧ ¬M.mem d K := by
  have p : V (base M) (fun b => diff M (read M H b) K) := d_diff (by fo) (V.const _)
  rw [remove,array_read (array_spec p) (degree_bound x),diff_spec]

theorem removed (h : unary M H) (K : M.obj) : unary M (remove M H K) := by
  intro x
  have s : M.sub (read M (remove M H K) (degree x)) (read M H (degree x)) :=
    fun _ u => ((remove_at _ _ _ _).mp u).1
  exact ⟨fin_sub (h x).1 s,fun _ u => (h x).2 _ (s _ u)⟩

def Diffuse (H : M.obj) (x : Real M) :=
  ∀ d, AE M (fun z => ¬M.mem d (out H x z))

theorem diffuse_iff (ad : AD M) (h : unary M H) (x : Real M) :
    Diffuse H x ↔ core H x = M.empty := by
  have p (d) : ¬ AE M (fun z => ¬M.mem d (out H x z)) ↔ M.mem d (core H x) :=
    pos_iff.symm.trans (core_pos ad h x M.empty d).symm
  constructor
  · intro u
    exact M.ext _ _ fun d => ⟨fun v => ((p _).mpr v (u d)).elim,
      fun v => (M.empty_spec _ v).elim⟩
  intro e d
  apply byContradiction
  intro n
  exact M.empty_spec _ (e ▸ (p d).mp n)

theorem remove_diffuse (ad : AD M) (h : unary M H) (x : Real M) :
    Diffuse (remove M H (core H x)) x := by
  intro d
  apply byContradiction
  intro p
  have pos : Positive M (single M M.empty) (fun t =>
      M.mem d (out (remove M H (core H x)) x (row M t M.empty))) := pos_iff.mpr p
  have e := (core_pos ad h x M.empty d).mpr
    (posImp pos (fun _ _ u => ((remove_at _ _ _ _).mp u).1))
  obtain ⟨_,_,u⟩ := Path.pos_exists pos
  exact ((remove_at _ _ _ _).mp u).2 e

theorem diffuse_rebase (ad : AD M) (h : unary M H) (x : Real M) (u : Diffuse H x) :
    AE M (fun y => Diffuse H (join x y)) :=
  (rebase ad h x).imp fun _ e =>
    (diffuse_iff ad h _).mpr (e.trans ((diffuse_iff ad h x).mp u))

theorem regular_size (ad : AD M) (H : M.obj) (x : Real M) :
    ∃ n, AE M (fun y => card M (out H x y) = n) := by
  apply stable_count (fair_facts_of_ad M ad) (finite_countable (single_fin M M.empty))
    (fun t => out H x (row M t M.empty)) (by unfold out row; cp223)
  intro r t _ _ f
  unfold out
  rw [jcong (x:=x) rfl (tail_degree (f M.empty (single_mem.mpr rfl)))]

/-- The same value of k works on almost every new base. -/
theorem size_rebase (ad : AD M) (H : M.obj) (x : Real M)
    (s : AE M (fun y => card M (out H x y) = n)) :
    AE M (fun y => AE M (fun z => card M (out H (join x y) z) = n)) := by
  have u := (join_law ad (fun y => card M (out H x y) = n)
    (by apply Num.eq _ (Num.const _); apply d_card; unfold out merge row; cp223)).mp s
  exact u.imp fun _ e => e.imp fun _ z => by rwa [out_assoc] at z

end IU223FO.Slice
