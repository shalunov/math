import IU863Depth
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Vote
open Masking Prefix
variable {U a b r s : Real M} {n h k m : N M}

def Always (U : Real M) (k h : N M) (a b : Real M) :=
  ∀ n, Pass U k h n a b

theorem alwaysD (U : Real M) (k h : N M) (p : RV A x) (q : RV A y) :
    D A (fun t => Always U k h (x t) (y t)) :=
  D.allN (passD U k h (Num.norm (V.last _)) p.up q.up)

theorem always_rel (U : Real M) (k h : N M) :
    ∃ P, ∀ a b, Rel P a b ↔ Always U k h a b := by
  let Y := M.power M.omega
  let t := fun z => ∃ a b, z = M.ordered a.v b.v ∧ Always U k h a b
  have d : D (base M) t := by
    apply D.exR; apply D.exR; apply D.and; · jl
    apply alwaysD <;> jl
  obtain ⟨P,w⟩ := sep (M.power (M.power Y)) d
  refine ⟨P,fun a b => ⟨fun u => ?_,fun v => ?_⟩⟩
  · obtain ⟨r,s,e,p⟩ := ((w _).mp u).2
    obtain ⟨l,q⟩ := op_inj (M:=M) e
    rwa [Real.ext l,Real.ext q]
  exact (w _).mpr ⟨IU863.pair_bound (M:=M)
    ((M.power_spec _ _).mpr a.sub) ((M.power_spec _ _).mpr b.sub),a,b,rfl,v⟩

theorem cutoff (U : Real M) (k h : N M) (a b : Real M) (l : N M) :
    ∃ n, ∀ i, i < l → Pass U k h n (move i a) (move i b) →
      Always U k h (move i a) (move i b) := by
  apply D.ind (r:=fun l =>
    ∃ n, ∀ i, i < l → Pass U k h n (move i a) (move i b) →
      Always U k h (move i a) (move i b))
    _ ⟨0,fun i e => (lt0 _ e).elim⟩ _ l
  · apply D.exN; apply D.allN; apply D.imp; · fg
    let i := Num.norm (V.last (base M).up)
    let p := moveX i (RV.const a)
    let q := moveX i (RV.const b)
    exact (passD U k h (Num.norm (V.last _)).up p q).imp (alwaysD _ _ _ p q)
  rintro i ⟨n,g⟩
  by_cases h' : Always U k h (move i a) (move i b)
  · refine ⟨n,fun j u t => ?_⟩
    rcases ltS.mp u with rfl|v
    · exact h'
    exact g _ v t
  obtain ⟨m,z⟩ := not_forall.mp h'
  refine ⟨cp n m,fun j u t => ?_⟩
  rcases ltS.mp u with rfl|v
  · exact (z (pass_mono (cpR _ _) t)).elim
  exact g _ v (pass_mono (cpL _ _) t)

theorem always_live (e : Always U k h a (mask a)) : ¬Dies U k h a := by
  obtain ⟨P,w⟩ := always_rel U k h
  apply not_not.mpr
  refine ⟨P,?_,(w _ _).mpr e⟩
  intro a b t
  have d := (w _ _).mp t
  obtain ⟨n,x⟩ := cutoff U k h a b (ev h)
  refine ⟨fun u => ?_,fun u => ?_,(pass_next.mp (d (S n))).2.2.map
    (fun i l v => (w _ _).mpr (x _ l v))⟩
  · obtain ⟨r,w'⟩ := (covered _ _ _).mp u
    exact (pass_next.mp (d (S r))).1 w'
  obtain ⟨r,w'⟩ := (covered _ _ _).mp u
  exact (pass_next.mp (d (S r))).2.1 w'

theorem live_always {P : M.obj} (u : Live P U k h) (t : Rel P a b) :
    Always U k h a b := by
  intro n
  apply D.ind (r:=fun n => ∀ a b, Rel P a b → Pass U k h n a b)
    _ (fun _ _ _ => pass_zero) _ n a b t
  · apply D.allR; apply D.allR; apply D.imp; · jl
    exact passD U k h (Num.norm (V.root M)).up.up (RV.view (V.last _)).up (RV.view (V.last _))
  intro i ih x y v
  obtain ⟨p,q,r⟩ := u _ _ v
  exact pass_next.mpr ⟨fun z => p (stage_open _ z),fun z => q (stage_open _ z),
    r.map (fun _ _ z => ih _ _ z)⟩

theorem dies_iff :
    Dies U k h a ↔ ∃ n, ¬Pass U k h n a (mask a) :=
  ⟨fun d => not_forall.mp (fun v => always_live v d),
    fun ⟨n,d⟩ ⟨_,l,g⟩ => d (live_always l g n)⟩

end Vote

end IU863.Labels
end
