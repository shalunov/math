import LoomWatcher
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}

def Collects (V : ZFCModel.{0}) (J B F v : V.obj) :=
  V.Map v J (C V) ∧ ∀ a, V.mem a J → ∀ n, V.mem n (V.app v a) ↔
    V.mem n V.omega ∧ ByWitness V B F a n

theorem collect_stems (V : ZFCModel.{0}) (J B F : V.obj) : ∃ v, Collects V J B F v := by
  obtain ⟨_,h⟩ := V.relate J (C V) (push V.omega (push B (V.env F))) (fun s =>
    ∀ n, V.mem n (s 1) ↔ V.mem n (s 2) ∧ ByWitness V (s 3) (s 4) (s 0) n)
    (by unfold ByWitness; int16410)
  change V.Rel J (C V) _ (fun a t => ∀ n, V.mem n t ↔ V.mem n V.omega ∧ ByWitness V B F a n) at h
  exact select h fun a _ => by
    obtain ⟨t,l⟩ := V.cut V.omega (push B (push F (V.env a)))
      (fun s => ByWitness V (s 1) (s 2) (s 3) (s 0)) (by unfold ByWitness; int16410)
    exact ⟨t,(V.laws.power_spec _ _).mpr (fun _ m => ((l _).mp m).1),l⟩

theorem keep_used (a : Numbering V B f) (j : Captures V f r t) (v : Trimmed V f r u)
    (b : V.atPair f x n) : V.mem n t ↔ V.mem n u := by
  have h {t} (j : Captures V f r t) : V.mem x r ↔ V.mem n t :=
    (j _).trans ⟨fun ⟨_,l,d⟩ => ((map_at a.2.1 l).symm.trans (map_at a.2.1 b)) ▸ d,
      fun d => ⟨_,b,d⟩⟩
  exact (h j).symm.trans (h (trim a j v))

theorem trim_probe (a : Numbering V B f) (j : Captures V f r t) (v : Trimmed V f r u)
    (p s H : V.obj) :
    Probe V V.omega (C V) f p s H t ↔ Probe V V.omega (C V) f p s H u := by
  refine and_congr (forall_congr' fun _ => imp_congr_right fun _ => imp_congr_right fun h =>
    keep_used a j v h.choose_spec.2) ?_
  refine forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => not_congr (exists_congr fun _ =>
      and_congr_left fun q => ?_)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,b,_⟩ := q
  exact keep_used a j v b

theorem trim_lookup (a : Numbering V B f) (j : Captures V f r t) (v : Trimmed V f r u) (x : V.obj) :
    Lookup V V.omega (C V) f x t ↔ Lookup V V.omega (C V) f x u :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => trim_probe a j v _ _ _

end IU13B2.Dyadic.InternalTree.Loom
