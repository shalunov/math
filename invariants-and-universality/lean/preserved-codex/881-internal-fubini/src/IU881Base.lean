import IU881Halves
/-! Isolate the base-decoding step. Failure to compute one of the
two halves persists on a translated random section without atoms. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

variable {p : Real M}

def forgets (K : M.obj) (p : Real M) :=
  Fair M fun y => ¬ below M (degree p) (obs K p y)

theorem diffuse_avoids (ad : AD M) (h : diffuse H p) (t : M.obj) :
    Fair M (fun y => obs H p y ≠ t) :=
  (decide_tail ad (p:=fun y => obs H p y = t)
    (fun v => (obsV H (RV.const _) v).eq (V.const _))
    (fun x y _ t => by rw [obs_tail H p t]; exact id)).resolve_left (h t)

theorem retains_or_forgets (ad : AD M) (H : M.obj) (p : Real M) :
    (Fair M fun y => below M (degree p) (obs H p y)) ∨ forgets H p :=
  decide_tail ad (p:=fun y => below M (degree p) (obs H p y))
    (fun v => belowD (V.const _) (obsV H (RV.const _) v))
    (fun x y _ t => by rw [obs_tail H p t]; exact id)

theorem both_halves (ad : AD M)
    (e : Fair M fun x => Fair M fun y =>
      below M (degree (join p x)) (obs H (join p x) y)) :
    Fair M fun z => below M (degree (join p z)) (obs H p z) := by
  let q := fun x y => below M (degree (join p x)) (obs H (join p x) y)
  have d : binaryD q := fun x y =>
    belowD (V.degree (joinV (RV.const _) x)) (obsV H (joinV (RV.const _) x) y)
  have t := (fubini ad d).mpr e
  apply (t.inter ((swap_joint q).mp t)).mono; intro z u
  let x := frontTape z
  let y := backTape z
  have a : below M (degree (join p x)) (obs H p z) := by
    have r := u.1; unfold q at r; rwa [obs_assoc,join_tapes] at r
  have b : below M (degree (join p y)) (obs H p z) := by
    have r := u.2; dsimp only [q] at r; rwa [obs_symm,obs_assoc,join_tapes] at r
  apply below_join (below_trans ((below_deg _ _).mpr (join_l _ _)) a)
  have s := below_join (below_trans ((below_deg _ _).mpr (join_r _ _)) a)
    (below_trans ((below_deg _ _).mpr (join_r _ _)) b)
  unfold x y at s; rwa [join_tapes] at s

def missedBase (M : Model.{u}) :=
  ∃ (p : Real M) (K : M.obj), Maps M (degrees M) (degrees M) K ∧
    diffuse K p ∧ forgets K p

theorem missed_base (ad : AD M) (bad : failsSlice M) : missedBase M := by
  obtain ⟨p,K,a,d,h⟩ := bad
  apply Classical.byContradiction; intro no
  have e : Fair M fun x => Fair M fun y =>
      below M (degree (join p x)) (obs K (join p x) y) :=
    (diffuse_sections ad (H:=K) (p:=p) d).mono fun x g =>
      (retains_or_forgets ad K (join p x)).resolve_right fun v => no ⟨_,K,a,g,v⟩
  exact proper M (((both_halves ad e).inter h).mono fun _ v => v.2 v.1)

theorem slice_equiv (ad : AD M) : failsSlice M ↔ missedBase M := by
  refine ⟨missed_base ad,?_⟩
  rintro ⟨p,K,a,d,h⟩
  exact ⟨p,K,a,d,h.mono fun y v e => v (below_trans ((below_deg _ _).mpr (join_l _ _)) e)⟩

end IU881.Freeze
