import TestJoin224
import LayoutJoin224
import SupportsJoin224
open IU16410 IU823FO IU222FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {M : Model.{u}} {I J a b r i H L G T U f : M.obj}

open IU224

def law (M : Model.{u}) (I G a : M.obj) :=
  onSet M (M.power (orbits M I G)) fun E => Typical M I fun r => M.mem (sample M I G a r) E

theorem law_mem (I G a E : M.obj) :
    M.mem E (law M I G a) ↔ M.sub E (orbits M I G) ∧
      Typical M I (fun r => M.mem (sample M I G a r) E) := by
  rw [law,on_iff _ (p:=fun E => Typical M I fun r => M.mem (sample M I G a r) E)
    (by apply d_typical; exact V.const _; unfold sample
        apply V.mem; apply orbitV; apply drawV; fo),M.power_spec]

theorem layoutOrbit (m : FairFacts M) (c : CountableIn M I) {e : M.obj}
    (l : Layout M I e) (j G a E : M.obj) :
    M.mem E (law M I G a) ↔ M.sub E (orbits M I G) ∧
      Typical M (single M j) (fun r => M.mem
        (sample M I G a (rows M I e (IU222FO.row M r j).v)) E) := by
  rw [law_mem]
  exact and_congr_right fun _ => layoutLaw m c l j
    ((orbitV _ _ (drawV _ _ (V.root M))).mem (V.const _))

def Transport (M : Model.{u}) (I G a J H b T U f : M.obj) :=
  push M (Cross M T (orbits M I G)) (orbits M J H) f
    (tensor M T U (orbits M I G) (law M I G a)) = law M J H b

theorem extract (m : FairFacts M) (cj : CountableIn M J)
    (hb : Rows M J b)
    (act : Action M J H) (p : Preserves M J H b)
    (u : UF M T U) (ex : Transport M I G a J H b T U f)
    (sub : M.sub L J) (K : M.obj) :
    ∃ C, M.mem C U ∧ M.sub C T ∧ ∀ t, M.mem t C →
      Typical M I (fun r => ∀ F, Head M L F → ∀ i, M.mem i F →
        ∀ y, M.mem y (out M I G a f t r) → Extend M L K b F i (IU224.restrict M F y)) := by
  let P := fun o => ∀ F, Head M L F → ∀ i, M.mem i F →
    ∀ y, M.mem y o → Extend M L K b F i (IU224.restrict M F y)
  have q : D (base M) P := by
    unfold P Extend erase single Good IU224.restrict X IU222FO.row IU224.graph
    repeat' first | with_reducible apply d_head | with_reducible apply V.pick | with_reducible apply d_diff | fc1
  obtain ⟨E,hE⟩ := sep (orbits M J H) q
  have z : M.mem E (law M J H b) := (law_mem _ _ _ _).mpr
    ⟨fun _ h => ((hE _).mp h).1,(tests m cj act hb p sub K).imp
      (fun r hr v => (hE _).mpr ⟨(orbits_mem _ _ _).mpr
        ⟨_,draw_maps _ _ (raw.mp hb) (raw.mp hr),rfl⟩,v⟩)⟩
  unfold Transport at ex
  rw [← ex,push_mem,tensor_mem] at z
  have w := z.2.2
  refine ⟨_,w,u.sub _ w,fun t ht => ?_⟩
  have v := ((law_mem _ _ _ _).mp ((large_mem _ _ _ _ _).mp ht).2).2
  exact v.imp fun r _ hv => ((hE _).mp ((inv_mem _ _ _ _).mp
    ((slice_mem _ _ _ _).mp hv).2).2).2

end Joined224
