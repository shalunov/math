import S223Law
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

theorem assoc (x y z : Real M) :
    degree (join x (join y z)) = degree (join (join x y) z) := by
  apply (degree_eq _ _).mpr
  exact ⟨join_le ((join_l _ _).trans (join_l _ _))
      (join_le ((join_r _ _).trans (join_l _ _)) (join_r _ _)),
    join_le (join_le (join_l _ _) ((join_l _ _).trans (join_r _ _)))
      ((join_r _ _).trans (join_r _ _))⟩

theorem comm (x y : Real M) : degree (join x y) = degree (join y x) :=
  (degree_eq _ _).mpr ⟨join_le (join_r _ _) (join_l _ _),join_le (join_r _ _) (join_l _ _)⟩

theorem out_assoc (H : M.obj) (x y z : Real M) : out H x (join y z) = out H (join x y) z := by
  unfold out
  rw [assoc]

theorem core_grows (ad : AD M) (h : unary M H) (x : Real M) :
    AE M (fun y => M.sub (core H x) (core H (join x y))) := by
  have a := (join_law ad (fun z => M.sub (core H x) (out H x z))
    (by unfold Sets.sub out merge row; cp223)).mp (core_data ad h x).2.2
  apply a.imp
  intro u e d hd
  apply (mem_core h _ _).mpr
  apply e.imp
  intro v g
  rw [out_assoc] at g
  exact g d hd

theorem core_size (ad : AD M) (h : unary M H) (x : Real M) :
    ∃ n, AE M (fun y => card M (core H (join x y)) = n) := by
  apply stable_count (fair_facts_of_ad M ad) (finite_countable (single_fin M M.empty))
    (fun r => core H (join x (row M r M.empty)))
  · apply d_core (V.const _)
    unfold row; cp223
  intro r t _ _ v
  exact core_congr h (jcong rfl (tail_degree (v M.empty (single_mem.mpr rfl))))

/-- Idempotence after a fresh fair extension. The common size is a number
of M. No choice of enumerations of sections is required. -/
theorem core_stable (ad : AD M) (h : unary M H) (x : Real M) :
    AE M (fun y => AE M (fun z => core H (join x y) = core H (join x (join y z)))) := by
  obtain ⟨n,s⟩ := core_size ad h x
  have b := (join_law ad (fun u => card M (core H (join x u)) = n)
    (by apply Num.eq _ (Num.const _); apply d_card; apply d_core (V.const _)
        unfold merge row; cp223)).mp s
  apply (s.both b).imp
  rintro y ⟨sy,byz⟩
  apply (byz.both (core_grows ad h (join x y))).imp
  rintro z ⟨e,v⟩
  have q := core_congr h (assoc x y z)
  rw [q] at e ⊢
  exact same_size_sub (core_data ad h _).1 (core_data ad h _).1 (sy.trans e.symm) v

theorem core_constant (ad : AD M) (h : unary M H) (x : Real M) :
    AE M (fun y => AE M (fun z => core H (join x y) = core H (join x z))) := by
  have u := core_stable ad h x
  have v := exchange ad (fun y z => core H (join x y) = core H (join x (join y z)))
    (by apply V.eq <;> apply d_core (V.const _) <;> unfold row <;> cp223) u
  apply (u.both v).imp
  rintro y ⟨a,b⟩
  apply (a.both b).imp
  rintro z ⟨e,f⟩
  exact e.trans ((core_congr h (jcong rfl (comm y z))).trans f.symm)

/-- Exactly the original core, almost surely, after incorporating a
fresh independent draw into the fixed oracle. -/
theorem rebase (ad : AD M) (h : unary M H) (x : Real M) :
    AE M (fun y => core H (join x y) = core H x) := by
  apply ((core_grows ad h x).both (core_constant ad h x)).imp
  rintro y ⟨a,b⟩
  apply M.ext
  intro d
  refine ⟨fun hd => ?_,fun hd => a _ hd⟩
  apply (mem_core h _ _).mpr
  apply (join_law ad (fun z => M.mem d (out H x z)) (by unfold out merge row; cp223)).mpr
  apply b.imp
  intro z e
  have k := (mem_core h (join x z) d).mp (e ▸ hd)
  exact AE.imp k (fun w h' => by rwa [out_assoc])

end IU223FO.Slice
