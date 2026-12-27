import IU881Avoidance
/-! Expand the base by half the input.  If the sections of a
symmetric degree-valued observation have atoms almost everywhere,
the observation is constant. -/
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


variable {p x y : Real M}
def obs (K : M.obj) (p x : Real M) := read M K (degree (join p x))

theorem obsV (K : M.obj) (u : RV A r) (v : RV A s) :
    V A (fun t => obs K (r t) (s t)) :=
  (V.const K).rd (V.degree (joinV u v))

theorem obs_tail (K : M.obj) (p : Real M)
    (h : ∀ i, n ≤ i → bit x i = bit y i) : obs K p x = obs K p y := by
  apply congrArg (read M K); apply (degree_eq _ _).mpr
  exact ⟨join_le (join_l _ _) ((tail_le _ h).trans (join_r _ _)),
    join_le (join_l _ _) ((tail_le n (fun i u => (h i u).symm)).trans (join_r _ _))⟩

theorem obs_assoc (K : M.obj) (p x y : Real M) :
    obs K (join p x) y = obs K p (join x y) := by
  apply congrArg (read M K); apply (degree_eq _ _).mpr
  exact ⟨join_le (join_le (join_l _ _) ((join_l _ _).trans (join_r _ _)))
      ((join_r _ _).trans (join_r _ _)),
    join_le ((join_l _ _).trans (join_l _ _))
      (join_le ((join_r _ _).trans (join_l _ _)) (join_r _ _))⟩

theorem obs_symm (K : M.obj) (p x y : Real M) :
    obs K (join p x) y = obs K (join p y) x := by
  apply congrArg (read M K); apply (degree_eq _ _).mpr
  exact ⟨join_le (join_le ((join_l _ _).trans (join_l _ _)) (join_r _ _))
      ((join_r _ _).trans (join_l _ _)),
    join_le (join_le ((join_l _ _).trans (join_l _ _)) (join_r _ _))
      ((join_r _ _).trans (join_l _ _))⟩

def diffuse (K : M.obj) (p : Real M) :=
  ∀ t, ¬Fair M fun z => obs K p z = t

theorem diffuseD (K : M.obj) (u : RV A r) : D A fun t => diffuse K (r t) := by
  apply D.all; apply D.neg
  apply fairD; intro Δ B l y e v
  exact (obsV K (r:=fun b => r (l b).1) (u.up.v.pull e) v).eq ((V.last A).pull e)

def typical (K : M.obj) (p x y : Real M) :=
  Fair M (fun z => obs K (join p x) z = obs K (join p x) y)

theorem typicalD (K : M.obj) (p : Real M) : binaryD (typical K p) := by
  intro Γ A x y u v
  have d := joinV (RV.const p) u
  apply fairD; intro Δ B l z e a
  exact (obsV K (r:=fun b => join p (x (l b))) (d.v.pull e) a).eq ((obsV K d v).pull e)

theorem diffuse_sections (ad : AD M) (h : diffuse H p) :
    Fair M (fun x => diffuse H (join p x)) := by
  have d := decide_tail ad (p:=fun x => diffuse H (join p x))
    (fun u => diffuseD H (joinV (RV.const _) u)) (by
      intro x y n e b t k
      apply b t; apply k.mono
      intro z u
      rw [obs_symm H p x z,obs_tail H (join p z) e,obs_symm]; exact u)
  refine d.resolve_right ?_
  intro c
  have u : Fair M fun x => Fair M (typical H p x) := by
    apply c.mono; intro x v
    obtain ⟨t,w⟩ := Classical.not_forall.mp v
    have g := not_not.mp w
    exact g.mono fun y e => g.mono fun _ q => q.trans e.symm
  obtain ⟨x,v⟩ := realize (u.inter ((interchange ad (p:=typical H p) (typicalD _ _)).mp u))
  obtain ⟨y,b⟩ := realize (v.1.inter v.2)
  let t := obs H (join p x) y
  apply h t
  have a : Fair M (fun z => Fair M (fun w => obs H (join p z) w = t)) := by
    apply (b.1.inter v.2).mono
    intro z e; apply e.2.mono; intro w q
    exact q.trans ((obs_symm _ _ _ _).trans e.1)
  apply ((fubini ad (p:=fun z w => obs H (join p z) w = t)
    (fun z w => (obsV H (joinV (RV.const _) z) w).eq (V.const _))).mpr a).mono
  intro z e; rwa [obs_assoc,join_tapes] at e

end IU881.Freeze
