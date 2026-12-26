import IU311Witness
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

theorem slot_windows {d f : M.obj} (hf : Injects M d f)
    (toN : ∀ x, M.mem x d → M.mem (read M f x) M.omega) :
    ∃ W, Windows M d W := by
  obtain ⟨p,_,he⟩ := map_exists M.omega (V.root _)
  have sub : M.sub M.omega (rangeOf M p) := by
    intro i hi
    exact (ranges_spec _ _ _).mpr ⟨(M.power_spec _ _).mpr (bounded_nat ⟨i,hi⟩),⟨i,hi⟩,he i hi⟩
  let s (w : N M) := cut M d fun x => M.mem (read M f x) (decode M p w)
  have spec (w) (x) : M.mem x (s w) ↔ M.mem x d ∧ M.mem (read M f x) (decode M p w) :=
    mem_cut _ (by obj311) _
  obtain ⟨W,hW,h⟩ := map_exists M.omega (f:=fun i => s (asN M i))
    (by unfold s; repeat' first | with_reducible apply vDecode | step311)
  have e (i : N M) : read M W i.v = s i := by rw [h _ i.ok,asN_v]
  refine ⟨W,hW,fun i => ?_,fun a ha ad => ?_⟩
  · rw [e i]
    refine ⟨?_,fun _ hx => ((spec _ _).mp hx).1⟩
    obtain ⟨n,t,_,inj,bound⟩ := (decode_fin p i).1
    obtain ⟨g,hg,eg⟩ := map_exists (s i) (f:=fun x => read M t (read M f x)) (by obj311)
    refine ⟨n,g,hg,fun x y hx hy eq => ?_,fun x hx => ?_⟩
    · rw [eg _ hx,eg _ hy] at eq
      obtain ⟨dx,sx⟩ := (spec _ _).mp hx
      obtain ⟨dy,sy⟩ := (spec _ _).mp hy
      exact hf _ _ dx dy (inj _ _ sx sy eq)
    · rw [eg _ hx]
      exact bound _ ((spec _ _).mp hx).2
  · obtain ⟨b,hb⟩ := IU823FO.replace a (f:=read M f) (by obj311)
    have sm := ha.image (f:=read M f) (by obj311) (b:=b) (fun y => (hb y).trans
      (exists_congr fun _ => and_congr_right fun _ => eq_comm))
    have sb : M.sub b (rangeOf M p) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := (hb y).mp hy
      exact sub _ (toN _ (ad _ hx))
    obtain ⟨w,hw⟩ := decode_all p sm sb
    refine ⟨w,M.ext _ _ fun x => ?_⟩
    rw [e,spec,hw,hb]
    exact ⟨fun ⟨dx,y,hy,eq⟩ => (hf _ _ dx (ad _ hy) eq).symm ▸ hy,
      fun hx => ⟨ad _ hx,_,hx,rfl⟩⟩

end IU311Internal
