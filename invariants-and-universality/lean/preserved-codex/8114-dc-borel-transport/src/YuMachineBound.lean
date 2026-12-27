import YuVisible

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

open Oracle Finite
variable {X Y : Real M} {e j₀ m n t : N M}

theorem low_le (a : N M) : lo a ≤ a := by
  unfold lo pick
  split
  · rename_i h
    obtain ⟨b,q⟩ := h.choose_spec.1
    exact ll (cpL _ b) (.inl q)
  exact zle _

def FitsState (m s : N M) :=
  lo (hi s) < m ∧ lo (hi (hi s)) < m ∧ hi (hi (hi s)) < m

theorem fits_cfg {a b c m : N M} (p : N M) (u : a < m) (v : b < m) (w : c < m) :
    FitsState m (cfg p a b c) := by
  simp only [FitsState,cfg,lo_cp,hi_cp]; exact ⟨u,v,w⟩

theorem fits_step {s : N M} (h : FitsState m s) (X : Real M) (e : N M) :
    FitsState (S m) (tick X e s) := by
  have a := trans h.1 (next m)
  have b := trans h.2.1 (next m)
  have c := trans h.2.2 (next m)
  unfold tick
  split
  · unfold act
    dsimp only
    split
    · apply fits_cfg _ _ b c
      unfold bit
      have z := llt (zle _) h.1
      split
      · exact ss.mpr z
      exact trans z (next _)
    split
    · exact fits_cfg _ (ss.mpr h.1) b c
    split
    · exact fits_cfg _ b c a
    split
    · exact fits_cfg _ a b c
    apply fits_cfg _ _ b c
    rcases casesN (lo (hi s)) with u|⟨i,u⟩
    · rw [u,pred0]; exact llt (zle _) a
    rw [u,pred_s]
    rw [u] at a
    exact trans (next _) a
  exact ⟨a,b,c⟩

theorem run_fits (X : Real M) (e j t : N M) :
    FitsState (plus (S j) t) (Oracle.run X e j t) := by
  apply D.ind (r:=fun i => FitsState (plus (S j) i) (Oracle.run X e j i)) _ _ _ t
  · let i := Num.norm (V.root M)
    let s := (FnV.fixed (runPC (X:=X) (Computes.kon e) (Computes.kon j) Computes.ident).1).call i
    let q := (Num.const (S j)).add i
    exact (s.hi.lo.lt q).and ((s.hi.hi.lo.lt q).and (s.hi.hi.hi.lt q))
  · rw [Oracle.run,iter_zero _ (tickStep X e),p0]
    exact fits_cfg _ (next _) (llt (zle _) (next _)) (llt (zle _) (next _))
  intro i h
  rw [Oracle.run,iter_succ _ (tickStep X e),ps]
  exact fits_step h _ _

theorem run_agrees (X Y : Real M) (e j t : N M)
    (v : Agree X Y (plus (S j) t)) : Oracle.run X e j t = Oracle.run Y e j t := by
  apply D.ind (r:=fun i => Agree X Y (plus (S j) i) →
    Oracle.run X e j i = Oracle.run Y e j i) _ _ _ t v
  · let i := Num.norm (V.root M)
    let f := fun r : Real M =>
      (FnV.fixed (runPC (X:=r) (Computes.kon e) (Computes.kon j) Computes.ident).1).call i
    exact (agreeD (RV.const _) (RV.const _) ((Num.const _).add i)).imp ((f X).eq (f Y))
  · intro _
    rw [Oracle.run,Oracle.run,iter_zero _ (tickStep X e),iter_zero _ (tickStep Y e)]
  intro i ih h
  rw [ps] at h
  have p := h.mono (le_of_lt (next _))
  have g := p _ (run_fits X e j i).1
  rw [Oracle.run,Oracle.run,iter_succ _ (tickStep X e),iter_succ _ (tickStep Y e)]
  change tick X e (Oracle.run X e j i) = tick Y e (Oracle.run Y e j i)
  rw [← ih p]
  unfold tick act
  rw [g]

theorem output_agrees (X Y : Real M) (e j n t : N M)
    (v : Agree X Y (plus (S j) n)) (l : t < n) :
    output X e j t = output Y e j t := by
  have a := v.mono (ll (low_le (lo t)) (ll (low_le t) (ll (le_of_lt l) (leQ _ _))))
  have p : Verified X (lo t) ↔ Verified Y (lo t) :=
    ⟨certificate_local a,certificate_local (fun i q => (a i q).symm)⟩
  have g := run_agrees X Y (hi e) j t (v.mono (le_of_lt (strictR _ l)))
  by_cases d : Verified Y (lo t) ∧ Row (lo t) (hi e) (cp j (lo (hi t))) (cp 1 (hi (hi t))) <;>
    simp only [output,certReport,counterOutput,p,g,d,ite_false]

end IU8114.Transport
