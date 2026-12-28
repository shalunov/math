import UpperRankStage
import IU13B1RegularSmall
set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H a f : M.obj}

/-- Exact range bound for any internal ordinal-small domain and an actual
model-coded map into the rank segment, with no external cardinal assumptions.
Collect rank witnesses with the original internal selection operation;
regularity bounds the selected rank map. -/
theorem rank_map_bounded (h : Inaccessible M κ) (v : levels M κ H)
    (sm : Small M κ a) (mf : M.Map f a (M.app H κ)) :
    ∃ b, M.mem b κ ∧ ∀ x, M.mem x a → M.mem (M.app f x) (M.app H b) := by
  obtain ⟨W,mH⟩ := v.1
  obtain ⟨R,rt⟩ := M.relate a κ (push f (M.env H))
    (fun s => ∃ y z, M.atPair (s 2) (s 0) y ∧ M.atPair (s 3) (s 1) z ∧ M.sub y z)
    (by int16410)
  change M.Rel a κ R (fun x i => ∃ y z, M.atPair f x y ∧
    M.atPair H i z ∧ M.sub y z) at rt
  obtain ⟨g,mg,select_spec⟩ := select rt (fun x hx => by
    have fx := mf.2 _ hx
    obtain ⟨i,hi,sub⟩ := (v.2 _ (at_top _ _) _).mp fx.1
    exact ⟨i,hi,_,_,fx.2,(mH.2 _ (below_top hi)).2,sub⟩)
  obtain ⟨b,hb,bound⟩ := small_bound h sm mg
  refine ⟨b,hb,fun x hx => ?_⟩
  have gx := mg.2 _ hx
  obtain ⟨y,z,fy,hz,sub⟩ := select_spec x hx
  exact (v.2 _ (below_top hb) _).mpr
    ⟨_,bound _ hx,by rwa [map_at mH hz,map_at mf fy]⟩

/-- Model-coded Replacement on a genuinely small domain: the actual image
is an internal set in the same rank segment. No range set, bound or
elementarity of the rank segment is supplied as a hypothesis. -/
theorem rank_map_image (h : Inaccessible M κ) (v : levels M κ H)
    (sm : Small M κ a) (mf : M.Map f a (M.app H κ)) :
    ∃ I, M.mem I (M.app H κ) ∧ ∀ y, M.mem y I ↔
      ∃ x, M.mem x a ∧ M.atPair f x y := by
  obtain ⟨b,hb,bound⟩ := rank_map_bounded h v sm mf
  obtain ⟨I,t⟩ := M.cut (M.app H b) (push a (M.env f))
    (fun s => ∃ x, M.mem x (s 1) ∧ M.atPair (s 2) x (s 0)) (by int16410)
  change ∀ y, M.mem y I ↔ M.mem y (M.app H b) ∧
    ∃ x, M.mem x a ∧ M.atPair f x y at t
  have Ih : M.mem I (M.app H κ) :=
    (v.2 _ (at_top _ _) _).mpr ⟨b,hb,fun y hy => ((t y).mp hy).1⟩
  refine ⟨I,Ih,fun y => ?_⟩
  exact ⟨fun q => ((t y).mp q).2,
    fun ⟨x,hx,graph⟩ => (t y).mpr ⟨map_at mf graph ▸ bound _ hx,x,hx,graph⟩⟩

end IU13B2.Dyadic.InternalTree.Loom

