import IU891UniformPrefix

/-! Accepted histories are dominated by the exact §8.9.2 terminal tower.
    We only need the forward implication at an accepted node. -/
open IU823FO IU881 Classical
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode decode_encode binary_iff vEncode vDecode)
open IU.SmallTests (MapTo Get Sub BorelSet Probability Large Child Miss Small PowerOf)
open IU821FO (AllOpen Dense Borel Rel)
open IU891.Ordered
open IU891.RandomSection (eval eval_rel)
noncomputable section
namespace IU891.Timed
open IU.SmallTests (Thin ManyThin Prefix FirstGood)
open Uniform
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {X Y U P O A B R L H F G x y z b c s t p q e a μ : M.obj}
variable {n i k m : N M} {W T : Word M} {u v r C E : Real M}
variable {Γ : Type u} {Δ : Ctx M Γ} {f g h : Γ → M.obj} {d j : Γ → N M}

theorem passed_large (hm : IU822Internal.fairCoin μ) (l : n ≤ W.n)
    (h : M.mem B (wordLaw W.w n)) :
    Large (schedule W n μ) n.v (passed W n B) (bits M) M.omega := by
  let P := schedule W n μ
  let U := passed W n B
  obtain ⟨T,ht,ends⟩ := IU.SmallTests.tower_exists (zf M) (omega M) n.ok P U (bits M)
  have root : ∀ x, Maps M (0 : N M).v (bits M) x → M.mem x U → M.mem x T := by
    refine backwards (r:=fun i => ∀ x, Maps M i.v (bits M) x → M.mem x U → M.mem x T)
      ?_ ?_ ?_ (zle n)
    · intro Γ Δ d hd
      unfold Maps
      sets881
      · exact hd.up.up.up
      · exact hd.up.up
    · intro x hx a
      exact (ends x (map_iff.mpr hx)).mpr a
    · intro i hi ih x hx a
      have m := map_iff.mpr hx
      have step : IU.SmallTests.Step P U x i.v (bits M) M.omega := by
        by_cases q : M.mem i.v W.tags
        · exact random_step l hi m q a hm
        · exact category_step l hi m q a μ
      apply (ht i.v x hi m).mpr
      apply step.mono (zf M)
      intro y z hz pass
      exact ih z (map_iff.mp (child_data m hz).1) pass
  have zeroM : MapTo M.empty (0 : N M).v (bits M) :=
    IU.SmallTests.EmptySet.map (show IU.SmallTests.EmptySet M.empty from M.empty_spec) _
  exact ⟨T,ht,⟨M.empty,M.empty_spec,root M.empty (map_iff.mp zeroM) (passed_root h)⟩,ends⟩

theorem Uniform.many_thin (large : Large P n.v A (bits M) M.omega)
    (thin : ∀ x, MapTo x n.v (bits M) → M.mem x A → Thin t x (bits M) M.omega) :
    ManyThin P n.v t (bits M) M.omega := by
  obtain ⟨b,hb⟩ := (zf M).cut (histories n) (fun v =>
    Thin (v (IU.SmallTests.param t)) (v IU.SmallTests.arg)
      (v (IU.SmallTests.param (bits M))) (v (IU.SmallTests.param M.omega)))
    (by apply IU.SmallTests.D.Thin)
  change ∀ x, M.mem x b ↔ M.mem x (histories n) ∧ Thin t x (bits M) M.omega at hb
  have e (x : M.obj) (hx : MapTo x n.v (bits M)) :
      M.mem x b ↔ Thin t x (bits M) M.omega :=
    (hb x).trans (and_iff_right (Uniform.member.mpr hx))
  exact ⟨b,IU.SmallTests.large_mono (zf M) (omega M) n.ok large
    (fun x hx h => (e x hx).mpr (thin x hx h)),e⟩

end IU891.Timed
