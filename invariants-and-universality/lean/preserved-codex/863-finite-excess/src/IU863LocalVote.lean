import IU863Survival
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

theorem move_modulus (l n : N M) :
    ∃ m, ∀ j, j < l → ∀ a b : Real M, Agree a b m → Agree (move j a) (move j b) n := by
  have t : Inside (fun z : N M => up (lo z) (hi z)) :=
    (show Computes id _ from
      (inc_comp Computes.ident.right.left).pair
        (flip_comp Computes.ident.left Computes.ident.right.right)).1
  obtain ⟨u,y⟩ := finite_bound t (cp l n)
  refine ⟨ev (cp (S u) n),fun j v a b e => ?_⟩
  obtain ⟨p,q⟩ := split_agree e
  apply Agree.mono _ (leP n n)
  apply join_agree _ (q.mono (cpR _ _))
  intro i f
  have z : cp j i < cp l n :=
    cp_lt (tll (strictR j f) (monoL _ (.inr v)))
  have g := y _ z
  rw [lo_cp,hi_cp] at g
  rw [roll_bit,roll_bit]
  exact p _ (tll (ltS.mpr g) (cpL _ _))

theorem back (p : Agree a b n) : Agree b a n := fun i l => (p i l).symm

def Width (U : Real M) (k h n m : N M) :=
  ∀ a b r s, Agree a r m → Agree b s m → Pass U k h n a b → Pass U k h n r s

theorem width (U : Real M) (k h n : N M) : ∃ m, Width U k h n m := by
  apply D.ind (r:=fun n => ∃ m, Width U k h n m)
    _ ⟨0,fun _ _ _ _ _ _ _ => pass_zero⟩ _ n
  · unfold Width
    apply D.exN; apply D.allR; apply D.allR; apply D.allR; apply D.allR
    apply D.imp; · jl
    apply D.imp; · jl
    let p := Num.norm (V.root M)
    exact (passD U k h p.up.up.up.up.up
      (RV.view (V.last (base M).up)).up.up.up
      (RV.view (V.last (base M).up.up)).up.up).imp
      (passD U k h p.up.up.up.up.up (RV.view (V.last _)).up (RV.view (V.last _)))
  rintro i ⟨m,t⟩
  obtain ⟨l,v⟩ := move_modulus (ev h) m
  refine ⟨cp l i,fun a b r s p q x => ?_⟩
  obtain ⟨u,w,d⟩ := pass_next.mp x
  exact pass_next.mpr ⟨fun y => u (stageL _ _ _ _ _ (back (p.mono (cpR _ _))) y),
    fun y => w (stageL _ _ _ _ _ (back (q.mono (cpR _ _))) y),
    d.map (fun j g e => t _ _ _ _ (v _ g _ _ (p.mono (cpL _ _)))
      (v _ g _ _ (q.mono (cpL _ _))) e)⟩

def Error (U : Real M) (k h n : N M) (a : Real M) := ¬Pass U k h n a (mask a)
theorem errorD (U : Real M) (k h : N M) (d : Num A i) (v : RV A x) :
    D A (fun t => Error U k h (i t) (x t)) :=
  (passD _ _ _ d v (maskD v)).neg

theorem errorR (U : Real M) (k h n : N M) : Region M (Error U k h n) :=
  fun x => errorD _ _ _ (Num.const _) x

theorem errorLocal (v : Width U k h n m) : Local (ev m) (Error U k h n) :=
  fun _ _ d e t => e (v _ _ _ _ ((back d).mono (leP _ _))
    ((mask_agree (back d)).mono (leP _ _)) t)

theorem error_mono (l : n ≤ m) : Error U k h n a → Error U k h m a :=
  fun p v => p (pass_mono l v)

end Vote

end IU863.Labels
end
