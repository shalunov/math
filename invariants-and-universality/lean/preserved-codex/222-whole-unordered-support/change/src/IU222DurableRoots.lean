import IU222DepthBudget
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {x W r : Real M} {l h n k : N M} {c : M.obj}

def Survives (x W : Real M) (k l h : N M) (r : Real M) :=
  ∀ n, ¬ExitTree x W (S k) l h n r

theorem survivesD (x W : Real M) (k l : N M) : ChoiceDef M (Survives x W k l) := by
  intro Γ A h r a v
  exact D.allN (exitD x W (S k) l a.up (Num.norm (V.last _)) v.up).neg

theorem survives_now (a : Survives x W k l h r) : ¬Avoid x W (S k) h r := by
  have t := a 0
  rwa [exit_zero] at t

theorem survives_more (a : Survives x W k l h r) (n : N M) :
    ¬Crowded l (ExitTree x W (S k) l (S h) n) r := by
  have t := a (S n)
  rw [exit_s] at t
  exact fun l => t (.inr l)

theorem durable_children (a : Survives x W k l h r) :
    ¬Crowded l (fun s => ¬Survives x W k l (S h) s) r := by
  let B := fun i => ¬Survives x W k l (S h) (shifts i r)
  let F := fun i n => B i → ExitTree x W (S k) l (S h) n (shifts i r)
  have d : SeqDef M F := by
    intro Γ A i n b v
    let t := shiftsD b (RV.const r)
    exact (survivesD x W k l (Num.const _) t).neg.imp
      (exitD x W (S k) l (Num.const _) v t)
  have w (i : N M) (_ : i < twice l) : ∃ n, F i n := by
    by_cases y : B i
    · obtain ⟨n,u⟩ := not_forall.mp y
      exact ⟨n,fun _ => not_not.mp u⟩
    exact ⟨0,fun p => (y p).elim⟩
  obtain ⟨n,g⟩ := finite_ceiling d (fun _ _ _ e p v => exit_grows e (p v)) _ w
  have d₁ : Region M (fun s => ¬Survives x W k l (S h) s) :=
    fun r => (survivesD _ _ _ _ (Num.const _) r).neg
  have t := (hits_card l (P:=fun s => ¬Survives x W k l (S h) s) d₁ r).subset
    (hits_card l (exitRegion x W (S k) l (S h) n) r)
    (fun i b => ⟨b.1,g i b.1 b.2⟩)
  exact fun v => survives_more a n (ll v t)

theorem survive_budget (ad : AD M) (x : Real M) (u : Bound W (S (S k)))
    (e : ¬Pressure x W k l) (h : N M) (v : 0 < k) :
    Thin (fun r => ¬Survives x W k l h r) (pred k) := by
  let F := ExitTree x W (S k) l h
  let T := fun n r => ¬Survives x W k l h r ∧ ¬F n r
  have d : ChoiceDef M T := fun n r => ((survivesD x W k l (Num.const _) r).neg).and
    (exitD x W (S k) l (Num.const _) n r).neg
  have y : AntitoneR T :=
    fun _ _ a _ z => ⟨z.1,fun b => z.2 (exit_grows a b)⟩
  obtain ⟨n,t⟩ := shrink_to_empty ad d y (fun _ v => (v 0).1 (fun i => (v i).2)) k
  have g := depth_budget x u e n h
  rcases casesN k with z|⟨i,z⟩
  · rw [z] at v; exact (ir _ v).elim
  subst k
  rw [pred_s]
  apply (g.either t).sub
  intro r a
  by_cases q : F n r
  · exact .inl q
  exact .inr ⟨a,q⟩

end IU222FO.Decode
