import RecodeObeys824
import TransLast824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree
open ConeMachine
universe u

theorem merge_equiv {M : Model.{u}} (h : ZF M.toSets) {x b : Real M}
    (side : Bool) (v : tle M.toSets (binary x) (binary b)) :
    equivalent M.toSets (binary b) (binary (mergePlay side x b)) := by
  have rb := bit_graph_real h b
  cases side
  · obtain ⟨D,d,w⟩ := binary_weave h b x
    exact ⟨(weave_projections h d w).1,weave_least h d w rb (tle_refl h rb) v⟩
  · obtain ⟨D,d,w⟩ := binary_weave h x b
    exact ⟨(weave_projections h d w).2,weave_least h d w rb v (tle_refl h rb)⟩

/-- A single internally coded Borel table map bounds the response degree on
every parameter. The same strategy is used on all opponent streams. -/
theorem recode_play {M : Sets.{u}} (h : ZF M) {W E f : M.obj}
    (w : Approx.works M W) (t : Game.turns M E) (mf : codedMap M f) (side : Bool) :
    ∃ Y, codedMap M Y ∧ ∀ r x, real M r → real M x → tle M (M.app Y r) x →
      ∀ T, Game.strategy M T → Game.describes h W (M.app f r) T →
        ∃ y, real M y ∧ equivalent M x y ∧ Game.obeys M E T y side := by
  obtain ⟨Y,m,d⟩ := recode_strategy (M:=modelOf h) h w side mf
  refine ⟨Y,m,?_⟩
  intro r x rr rx v T st dt
  let b := streamReal (modelOf h) x
  let y := streamReal (modelOf h) (M.app Y r)
  have eb : binary b = x := graph_streamReal (M:=modelOf h) h rx
  have ey : binary y = M.app Y r := graph_streamReal (M:=modelOf h) h (Word.image m.1 rr)
  rw [← eb,← ey] at v
  obtain ⟨a,o⟩ := merge_obeys h t st side b
  obtain ⟨D,u,g⟩ := binary_weave h y b
  have rb := bit_graph_real h b
  have l := weave_least h u g rb v (tle_refl h rb)
  have p := decode_reduces h d rr t dt o
  have r' := tle_trans h (bit_graph_real h a) g.1 rb p l
  refine ⟨_,bit_graph_real (M:=modelOf h) h (mergePlay side a b),?_,o⟩
  rw [← eb]
  exact merge_equiv (x:=a) (b:=b) h side r'

end Brief824.Degree
