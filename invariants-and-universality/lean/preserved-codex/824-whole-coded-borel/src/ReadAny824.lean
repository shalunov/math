import ReadAnyName824
import Presentation824
import IU11121Model
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
namespace Brief824.Degree
open Relative
variable {V : ZFCModel.{0}} (h : ZF V.toSets) (z : Relative.choice V.toSets)
variable {G : Set V.obj} (g : Generic (coinOrder (V:=V) h z) G)

theorem read_any_subset (x : g.Domain) :
    ∃ Y, events V.toSets Y ∧ ∀ i, nat V.toSets i →
        (g.mem (check (coinPresentation (V:=V) h z) g i) x ↔ V.app Y i ∈ G) :=
  ReadAny.any_events h z (coinPresentation (V:=V) h z) g false x

/-- For every binary real in the extension, there is one simultaneous
sequence of Borel events in the ground whose generic values are its bits. -/
theorem read_any_real {x : (extension (coinPresentation (V:=V) h z) g).obj} (rx : real (extension (coinPresentation (V:=V) h z) g).toSets x) :
    ∃ Y, events V.toSets Y ∧ ∀ i, nat V.toSets i →
        ((extension (coinPresentation (V:=V) h z) g).app x (check (coinPresentation (V:=V) h z) g i) = (extension (coinPresentation (V:=V) h z) g).one ↔ V.app Y i ∈ G) := by
  obtain ⟨Y,m,t⟩ := ReadAny.any_events h z (coinPresentation (V:=V) h z) g true x
  refine ⟨Y,m,?_⟩
  intro i ni
  have v := t i ni
  change g.mem (check (coinPresentation (V:=V) h z) g (V.ordered i V.one)) x ↔ V.app Y i ∈ G at v
  have e : check (coinPresentation (V:=V) h z) g V.one = (target (coinPresentation (V:=V) h z) g).one := old_succ (coinPresentation (V:=V) h z) g V.empty
  rw [old_ordered (coinPresentation (V:=V) h z) g,e] at v
  change (extension (coinPresentation (V:=V) h z) g).atPair x (check (coinPresentation (V:=V) h z) g i) (extension (coinPresentation (V:=V) h z) g).one ↔ _ at v
  refine Iff.trans ?_ v
  have a : (extension (coinPresentation (V:=V) h z) g).mem (check (coinPresentation (V:=V) h z) g i) (extension (coinPresentation (V:=V) h z) g).omega := (old_iff (coinPresentation (V:=V) h z) g i V.omega).mpr ni
  refine ⟨?_,fun b => map_at (M:=extension (coinPresentation (V:=V) h z) g) rx b⟩
  intro eq
  exact eq ▸ (rx.2 _ a).2

end Brief824.Degree
