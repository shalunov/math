import IU862BitGraph

open IU16410 IU823FO IU882
noncomputable section
namespace IU862.Native.Bridge
universe u
open IU822Internal
variable {M : Model.{u}}

open IU822Internal.DiagProb IU862.Native.Iteration.Raw

variable {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj}

def pull (M : Model.{u}) (B : M.obj) :=
  collect M (fun x => M.mem x (C M) ∧ M.mem (encode (view M x)) B)

theorem pull_spec (B x : M.obj) :
    M.mem x (pull M B) ↔ M.mem x (C M) ∧ M.mem (encode (view M x)) B :=
  collect_spec _ (sep (C M) ((vEncode (RV.view (V.root M))).mem (V.const B))) x

theorem pull_real (B : M.obj) (r : IU823FO.Real M) :
    M.mem r.v (pull M B) ↔ M.mem (encode r) B := by
  rw [pull_spec,view_eq,and_iff_right (show M.mem r.v (C M) from (M.power_spec _ _).mpr r.sub)]

theorem vPull (d : V A f) : V A (fun a => pull M (f a)) := by
  apply V.spec (r := fun a t => ∀ x, M.mem x t ↔ M.mem x (C M) ∧ M.mem (encode (view M x)) (f a))
  · apply D.all
    exact ((V.last _).mem (V.last A).up).iff (((V.last _).mem (V.const _)).and
      ((vEncode (RV.view (V.last _))).mem d.up.up))
  · exact fun a t => ⟨fun e => M.ext _ _ fun x => (e x).trans (pull_spec _ _).symm,
      fun e => e.symm ▸ pull_spec (f a)⟩

def liftSet (M : Model.{u}) (B : M.obj) :=
  collect M (fun z => M.mem z (bits M) ∧ M.mem (decode M z).v B)

theorem liftSet_spec (B z : M.obj) :
    M.mem z (liftSet M B) ↔ binary z ∧ M.mem (decode M z).v B := by
  exact (collect_spec _ (sep (bits M) ((vDecode (V.root M)).v.mem (V.const B))) z).trans
    (and_congr_left' (bits_spec z))

theorem liftSet_real (B : M.obj) (r : IU823FO.Real M) :
    M.mem (encode r) (liftSet M B) ↔ M.mem r.v B := by
  rw [liftSet_spec,decode_encode,and_iff_right (encode_binary r)]

theorem vLiftSet (d : V A f) : V A (fun a => liftSet M (f a)) := by
  apply V.spec (r := fun a t => ∀ z, M.mem z t ↔ binary z ∧ M.mem (decode M z).v (f a))
  · apply D.all
    exact ((V.last _).mem (V.last A).up).iff
      ((((V.last _).mem (V.const (bits M))).congr (fun _ => bits_spec _)).and
        ((vDecode (V.last _)).v.mem d.up.up))
  · exact fun a t => ⟨fun e => M.ext _ _ fun z => (e z).trans (liftSet_spec _ _).symm,
      fun e => e.symm ▸ liftSet_spec (f a)⟩

theorem native_point {x : M.obj} (h : M.mem x (C M)) :
    ∃ r : IU823FO.Real M, x = r.v := ⟨⟨x,(M.power_spec _ _).mp h⟩,rfl⟩

theorem pull_sub (B : M.obj) : M.sub (pull M B) (C M) :=
  fun _ h => ((pull_spec _ _).mp h).1

theorem liftSet_sub (B : M.obj) : cantorSubset (liftSet M B) :=
  fun _ h => ((liftSet_spec _ _).mp h).1

theorem pull_liftSet {B : M.obj} (h : M.sub B (C M)) : pull M (liftSet M B) = B := by
  apply M.ext
  intro x
  by_cases hx : M.mem x (C M)
  · obtain ⟨r,rfl⟩ := native_point hx
    rw [pull_real,liftSet_real]
  · exact iff_of_false (fun e => hx (pull_sub _ _ e)) (fun e => hx (h _ e))

theorem liftSet_pull {B : M.obj} (h : cantorSubset B) : liftSet M (pull M B) = B := by
  apply M.ext
  intro z
  by_cases hz : binary z
  · obtain ⟨r,rfl⟩ := binary_iff.mp hz
    rw [liftSet_real,pull_real]
  · exact iff_of_false (fun e => hz (liftSet_sub _ _ e)) (fun e => hz (h _ e))

theorem liftSet_cylinder (r : IU823FO.Real M) (n : N M) :
    cylinder (liftSet M (TapeCylinder M n r)) (encode r) n.v := by
  intro z
  by_cases hz : binary z
  · obtain ⟨s,rfl⟩ := binary_iff.mp hz
    rw [mem_iff,liftSet_real,tapeCylinder_spec,view_eq,
      and_iff_right (show M.mem s.v (C M) from (M.power_spec _ _).mpr s.sub),
      and_iff_right hz,agrees_iff]
    exact ⟨fun h k hk => (h k hk).symm,fun h k hk => (h k hk).symm⟩
  · exact iff_of_false (fun e => hz (liftSet_sub _ _ e)) (fun e => hz e.1)

theorem pull_cylinder {B : M.obj} {r : IU823FO.Real M} {n : N M}
    (e : cylinder B (encode r) n.v) : pull M B = TapeCylinder M n r := by
  have h : B = liftSet M (TapeCylinder M n r) :=
    M.ext _ _ fun z => (e z).trans ((liftSet_cylinder r n z).symm)
  rw [h,pull_liftSet (tapeCylinder_clopen n r).1]

end IU862.Native.Bridge
end
