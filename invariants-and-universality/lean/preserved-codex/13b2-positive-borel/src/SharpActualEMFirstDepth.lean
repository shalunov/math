import SharpActualEMLocalDepth
import SharpActualEMQuantifierReturn
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A i K O C E S t W Q D F T : V.obj}

/-- At a limit input level, every selector value is already obtained
from a single earlier level. The return set Y is arbitrary. -/
theorem sharp_actual_em_depth_rows_limit (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A t W Q D F T)
    (it : V.mem i t) (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z) (Y : V.obj) :
    sharpEMDepthRows G K Y W Q T ↔
      ∀ b X, V.mem b i → relativeLast V (sharpMarkedDefBase V A) b X →
        sharpEMDepthRows G X Y W Q T := by
  constructor
  · intro rows b X bi level p d a y pc dc pd am fail
    have xk := (sharp_actual_em_canonical_initial f.1.1 f.1.2 (ord_mem f.1.1 bi)
      (.inr bi) level).1
    exact rows p d a y pc dc pd (sharp_em_map_widen am xk) fail
  · intro earlier p d a y pc dc pd am fail
    obtain ⟨b,X,h,bi,level,hm,fail'⟩ := sharp_actual_em_failure_shrink G f g it lim dc am fail
    exact earlier b X bi level p d h y pc dc pd hm fail'

private def emBadInput (V : ZFCModel.{0}) (A C Bdy K W R b : V.obj) : Prop :=
  ∃ X O M E S, sharpEMCutFrame V A b X O M E S ∧ ¬ sharpEMDepthTest V C Bdy X K W R

private theorem emBadInputDef :
    sharpEMUniform (fun M s => emBadInput M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0)) := by
  unfold emBadInput
  repeat first | apply sharp_actual_em_uniform_cut_frame | apply sharp_actual_em_uniform_depth_test
               | apply sharpEMUniform.neg | apply sharpEMUniform.both | apply sharpEMUniform.some

/-- The first input level whose least failures escape the fixed return
level is a successor. Minimality is taken inside the original model. -/
theorem sharp_actual_em_first_depth (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A t W Q D F T)
    (it : V.mem i t) (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z)
    (bad : ¬ sharpEMNegativeClosed G K W Q T) :
    ∃ c b X, V.mem b i ∧ V.mem c b ∧ b = V.succ c ∧
      relativeLast V (sharpMarkedDefBase V A) b X ∧ (¬ sharpEMDepthRows G X K W Q T) ∧
      ∀ z Y, V.mem z b → relativeLast V (sharpMarkedDefBase V A) z Y →
        sharpEMDepthRows G Y K W Q T := by
  obtain ⟨_,_,_,R,_,reader⟩ := sharp_actual_em_slice_reader G g.2
  obtain ⟨N,read⟩ := V.cut i (push A (push G.C (push G.Bdy (push K (push W (V.env R))))))
    (fun s => emBadInput V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0)) (emBadInputDef.asDef V)
  change ∀ b, V.mem b N ↔ V.mem b i ∧ emBadInput V A G.C G.Bdy K W R b at read
  have test (b X : V.obj) (bi : V.mem b i) (lev : relativeLast V (sharpMarkedDefBase V A) b X) :
      sharpEMDepthRows G X K W Q T ↔ sharpEMDepthTest V G.C G.Bdy X K W R := by
    have xw := (sharp_actual_em_canonical_initial g.1.1 g.1.2 (ord_mem f.1.1 bi)
      (.inr (g.1.1.1 _ it _ bi)) lev).1
    exact sharp_actual_em_depth_test G f g ((V.mem_succ _ _).mpr (.inl it)) xw reader
  have good (b X : V.obj) (bi : V.mem b i) (lev : relativeLast V (sharpMarkedDefBase V A) b X)
      (outside : ¬ V.mem b N) : sharpEMDepthRows G X K W Q T := by
    obtain ⟨O',C',E',S',cut,_⟩ := sharp_actual_em_cut_frame (ord_mem f.1.1 bi) lev
    apply (test _ _ bi lev).mpr
    exact Classical.byContradiction fun no =>
      outside ((read b).mpr ⟨bi,X,O',C',E',S',cut,no⟩)
  have ne : N ≠ V.empty := by
    intro e
    apply bad
    exact (sharp_actual_em_depth_rows_limit G f g it lim K).mpr
      (fun b X bi lev => good b X bi lev (fun bn => V.laws.empty_spec b (e ▸ bn)))
  obtain ⟨b,bn,least⟩ := V.laws.foundation N ne
  obtain ⟨bi,X,_,_,_,_,cut,no⟩ := (read b).mp bn
  have lev := sharp_actual_em_order_last cut.1.2
  have fail : ¬ sharpEMDepthRows G X K W Q T := fun rows => no ((test _ _ bi lev).mp rows)
  have earlier (z Y : V.obj) (zb : V.mem z b)
      (level : relativeLast V (sharpMarkedDefBase V A) z Y) : sharpEMDepthRows G Y K W Q T :=
    good z Y (f.1.1.1 _ bi _ zb) level (least _ zb)
  have succ : ∃ c, V.mem c b ∧ b = V.succ c := by
    apply Classical.byContradiction
    intro lb
    exact fail ((sharp_actual_em_depth_rows_limit G cut g (g.1.1.1 _ it _ bi) lb K).mpr earlier)
  obtain ⟨c,cb,e⟩ := succ
  exact ⟨c,b,X,bi,cb,e,lev,fail,earlier⟩

end IU13B2.Dyadic.InternalTree.Loom
