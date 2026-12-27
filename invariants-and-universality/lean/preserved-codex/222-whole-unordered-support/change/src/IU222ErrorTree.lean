import IU222MajorityLayer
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

def Layer (x W : Real M) (k l : N M) (H : N M → N M → Real M → Prop)
    (h n : N M) (r : Real M) :=
  Avoid x W k h r ∨ ∃ t, n = S t ∧ Crowded l (H (S h) t) r

theorem layerDef (x W : Real M) (k l : N M) {H : N M → N M → Real M → Prop}
    (d : StagesD M H) : StagesD M (Layer x W k l H) := by
  intro Γ A h n r a b v
  let t := Num.norm (V.last A)
  apply D.or (avoidD x W k a v)
  apply D.exN
  apply D.and (b.up.eq t.s)
  apply crowdD l v.up
  exact d a.s.up.up t.up (shiftsD (Num.norm (V.last _)) v.up.up)

def Barrier (x W : Real M) (k l : N M) (c : M.obj) :=
  ∀ h n r, Layer x W k l (Marked M c) h n r → Marked M c h n r

theorem barrierD (x W : Real M) (k l : N M) {c : Γ → M.obj} (u : V A c) :
    D A (fun t => Barrier x W k l (c t)) := by
  apply D.allN; apply D.allN; apply allR
  let h := (Num.norm (V.last A)).up.up
  let n := (Num.norm (V.last A.up)).up
  let r := RV.view (V.last A.up.up)
  apply D.imp _ (markedD u.up.up.up h n r)
  apply D.or (avoidD x W k h r)
  apply D.exN
  let t := Num.norm (V.last A.up.up.up)
  apply D.and (n.up.eq t.s)
  apply crowdD l r.up
  exact markedD u.up.up.up.up.up h.s.up.up t.up (shiftsD (Num.norm (V.last _)) r.up.up)

def ExitTree (x W : Real M) (k l h n : N M) (r : Real M) :=
  ∀ c, Barrier x W k l c → Marked M c h n r

theorem exitD (x W : Real M) (k l : N M) : StagesD M (ExitTree x W k l) := by
  intro Γ A h n r a b v
  exact D.all ((barrierD x W k l (V.last A)).imp (markedD (V.last A) a.up b.up v.up))

theorem exitRegion (x W : Real M) (k l h n : N M) : Region M (ExitTree x W k l h n) :=
  fun v => exitD x W k l (Num.const _) (Num.const _) v

theorem layer_mono {H J : N M → N M → Real M → Prop} (u : StagesD M H)
    (v : StagesD M J) (a : ∀ h n r, H h n r → J h n r)
    (s : Layer x W k l H h n r) : Layer x W k l J h n r := by
  rcases s with z|⟨t,y,e⟩
  · exact .inl z
  exact .inr ⟨t,y,crowd_up (fun r => u (Num.const _) (Num.const _) r)
    (fun r => v (Num.const _) (Num.const _) r) (a _ _) e⟩

theorem exit_join (s : Layer x W k l (ExitTree x W k l) h n r) :
    ExitTree x W k l h n r := by
  intro c a
  have d : StagesD M (Marked M c) := fun h n r => markedD (V.const _) h n r
  exact a h n r (layer_mono (exitD x W k l) d (fun _ _ _ z => z c a) s)

theorem exit_iff (x W : Real M) (k l h n : N M) (r : Real M) :
    ExitTree x W k l h n r ↔ Layer x W k l (ExitTree x W k l) h n r := by
  refine ⟨?_,exit_join⟩
  have d : StagesD M (Layer x W k l (ExitTree x W k l)) :=
    layerDef x W k l (exitD x W k l)
  obtain ⟨c,b⟩ := stages_code d
  have u : StagesD M (Marked M c) := fun h n r => markedD (V.const _) h n r
  have a : Barrier x W k l c := by
    intro i j s p
    exact (b i j s).mpr (layer_mono u (exitD x W k l)
      (fun i j s v => exit_join ((b i j s).mp v)) p)
  exact fun z => (b h n r).mp (z c a)

theorem exit_zero (x W : Real M) (k l h : N M) :
    ExitTree x W k l h 0 = Avoid x W k h := by
  funext r; apply propext
  rw [exit_iff,Layer]
  exact ⟨fun z => z.resolve_right fun ⟨t,e,_⟩ => lt0 t (e.symm ▸ next t),Or.inl⟩

theorem exit_s (x W : Real M) (k l h n : N M) :
    ExitTree x W k l h (S n) =
      (fun r => Avoid x W k h r ∨ Crowded l (ExitTree x W k l (S h) n) r) := by
  funext r; apply propext
  rw [exit_iff,Layer]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨t,e,v⟩
    have z := congrArg pred e
    rw [pred_s,pred_s] at z
    rwa [z]
  exact fun v => ⟨n,rfl,v⟩

end IU222FO.Decode
