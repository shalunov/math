import SharpActualEMStockEscape
import SharpActualEMFragment
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v I Z Y σ τ L M : V.obj} {G : SharpEMDecoder V}
variable {H : V.obj → Prop} {i j X W Q D F T U O C E S p d a : V.obj}

/-- Agreement on the actual negative graph and on all lower return
tests through any two adherent caps. Neither one has to be a word point. -/
theorem sharp_actual_em_adherent_graph (G : SharpEMDecoder V)
    (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    (hi : sharpEMAdherent V H i) (hj : sharpEMAdherent V H j)
    (f : sharpEMCutFrame V A i U O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (xu : V.sub X U) (xw : V.sub X W) (pc : V.mem p G.C) (dc : V.mem d G.C)
    (pd : V.atPair G.Bdy p d) (am : V.Map a V.omega X) :
    ∀ y, sharpEMLeastFailure V U O S d a y ↔ sharpEMLeastFailure V W Q T d a y := by
  obtain ⟨t,ht,it,jt⟩ := sharp_actual_em_receiver_above_two
    (fun _ h => (tail.ord _ h).1) (sharp_actual_em_receiver_cofinal og tail.blocks) f.1.1 g.1.1
  obtain ⟨_,_,_,_,_,h⟩ := sharp_actual_em_cut_at A (tail.ord _ ht).1
  have cl := sharp_actual_em_adherent_return G og ag tail hi (.inl ht) f h it
  have cr := sharp_actual_em_adherent_return G og ag tail hj (.inl ht) g h jt
  intro y
  exact (sharp_actual_em_negative_graph G f h it cl pc dc pd (sharp_em_map_widen am xu) y).trans
    (sharp_actual_em_negative_graph G g h jt cr pc dc pd (sharp_em_map_widen am xw) y).symm

/-- The failing body, assignment and actual least witness are chosen
before the higher cap. At the first bad input there is a new entry, and
neither a quantifier-free nor a membership-guarded body can fail here. -/
theorem SharpEMBoundedTest.persistent (test : SharpEMBoundedTest G A γ k v I Z)
    (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    (hv : sharpEMAdherent V H v) (ik : V.mem i k) (gi : V.mem γ i)
    (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z)
    (f : sharpEMCutFrame V A i U O C E S) (out : ¬ V.mem i I) :
    ∃ c b X B p d a y, V.mem b i ∧ b = V.succ c ∧
      relativeLast V (sharpMarkedDefBase V A) b X ∧
      relativeLast V (sharpMarkedDefBase V A) c B ∧
      V.mem p G.C ∧ V.mem d G.C ∧ V.atPair G.Bdy p d ∧
      ¬ sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d ∧ ¬ sharpEMGuarded G d ∧
      V.Map a V.omega X ∧ (∃ h, V.mem h V.omega ∧ ¬ V.mem (V.app a h) B) ∧ ¬ V.mem y U ∧
      (∀ t, V.mem b t → V.mem t (V.succ i) → ¬ V.mem t I ∧ ¬ sharpEMAdherent V H t) ∧
      ∀ t W Q D F T, sharpEMAdherent V H t → V.mem i t →
        sharpEMCutFrame V A t W Q D F T → sharpEMLeastFailure V W Q T d a y := by
  obtain ⟨_,_,_,_,_,R,g,ranks,read,_⟩ := test.data
  have iv := g.1.1.1 _ test.above _ ik
  obtain ⟨c,b,X,B,p,d,a,y,bi,_,eq,lx,lb,_,pc,dc,pd,am,fail,esc,new⟩ :=
    sharp_actual_em_new_entry G f g iv lim (fun cl => out ((test.return_at ik gi lim f g).mpr cl))
  have ob := ord_mem f.1.1 bi
  have xu := (sharp_actual_em_canonical_initial f.1.1 f.1.2 ob (.inr bi) lx).1
  have xg := (sharp_actual_em_canonical_initial g.1.1 g.1.2 ob (.inr (g.1.1.1 _ iv _ bi)) lx).1
  have au := (sharp_actual_em_history_mark ag f.1.1 gi (sharp_actual_em_order_last f.1.2)).2.1
  have ma := sharp_em_map_widen am xu
  refine ⟨c,b,X,B,p,d,a,y,bi,eq,lx,lb,pc,dc,pd,?_,?_,am,new,esc,?_,?_⟩
  · exact fun qf => esc (sharp_actual_em_quantifier_return G f g iv lim au dc qf ma fail)
  · exact fun guard => esc (sharp_actual_em_guarded_return G f g iv dc guard ma fail)
  · intro t bt ti
    have ot := ord_mem (sharp_em_succ_ordinal f.1.1) ti
    have tv : V.mem t v := ((V.mem_succ _ _).mp ti).elim (g.1.1.1 _ iv _) (fun e => e.symm ▸ iv)
    obtain ⟨_,_,_,_,_,h⟩ := sharp_actual_em_cut_at A ot
    have level := sharp_actual_em_order_last h.1.2
    have sub := (sharp_actual_em_canonical_prior ot f.1.1 ti h.1.2 f.1.2).1
    have small := (sharp_actual_em_canonical_initial ot h.1.2 ob (.inr bt) lx).1
    constructor
    · intro good
      have rank : V.mem (V.app R b) (V.succ t) := by
        rw [eq] at bt ⊢
        exact ((read _).mp good).2.2 c bt
      have rows := (ranks.read _ _ _ _ bt ((V.mem_succ _ _).mpr (.inl tv)) lx level).mpr rank
      exact esc (sub _ (rows _ _ _ _ pc dc pd am fail))
    · intro ht
      have closed := sharp_actual_em_adherent_return G og ag tail ht hv h g tv
      exact esc (sub _ (closed _ _ _ _ pc dc pd (sharp_em_map_widen am small) fail))
  intro t W Q D F T ht it h
  have xw := (sharp_actual_em_canonical_initial h.1.1 h.1.2 ob (.inr (h.1.1.1 _ it _ bi)) lx).1
  exact (sharp_actual_em_adherent_graph G og ag tail hv ht g h xg xw pc dc pd am y).mp fail

end IU13B2.Dyadic.InternalTree.Loom
