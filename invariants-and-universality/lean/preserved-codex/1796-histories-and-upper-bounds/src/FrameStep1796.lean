import InverseControl1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {V F N W U i j C a b : M.obj}

/-- Frames assign all variables at each valuation. At a designated slot,
    either copy a coordinate or select a witness if one exists. -/
def ExceptAt (M : ZFCModel.{0}) (i a b : M.obj) :=
  ∀ j x y, j ≠ i → M.atPair a j x → M.atPair b j y → x = y

def Fill (M : ZFCModel.{0}) (V C i j a b z : M.obj) :=
  ExceptAt M i a z ∧
  (C = V → ∀ x y, M.atPair b j x → M.atPair z i y → x = y) ∧
  ((∃ t, M.mem t C ∧ ExceptAt M i a t) → M.mem z C)

def RowFill (M : ZFCModel.{0}) (V C i j p q r : M.obj) :=
  ∀ Y a b z, M.atPair p Y a → M.atPair q Y b → M.atPair r Y z → Fill M V C i j a b z

theorem except_iff (ma : M.Map a M.omega X) (mb : M.Map b M.omega X) (i : M.obj) :
    ExceptAt M i a b ↔ ∀ j, M.mem j M.omega → j ≠ i → M.app a j = M.app b j := by
  refine ⟨fun h _ hj n => h _ _ _ n (ma.2 _ hj).2 (mb.2 _ hj).2,?_⟩
  intro h j x y n u v
  rw [← map_at ma u,← map_at mb v]
  exact h _ (pair_domain ma u).1 n

theorem fill_one (cal : Calculus M X V F) (hc : M.mem C F)
    (hi : M.mem i M.omega) (hj : M.mem j M.omega) (ha : M.mem a V) (hb : M.mem b V) :
    ∃ z, M.mem z V ∧ Fill M V C i j a b z := by
  have ma := (cal.space _).mp ha
  have mb := (cal.space _).mp hb
  by_cases top : C = V
  · subst C
    obtain ⟨z,m,d⟩ := change_one ma (mb.2 _ hj).1 i
    have hz := (cal.space _).mpr m
    refine ⟨z,hz,(except_iff ma m _).mpr (fun _ ht h => ((d _ ht).2 h).symm),?_,fun _ => hz⟩
    intro _ x y p q
    exact (map_at mb p).symm.trans (((d _ hi).1 rfl).symm.trans (map_at m q))
  by_cases e : ∃ z, M.mem z C ∧ ExceptAt M i a z
  · obtain ⟨z,hz,t⟩ := e
    exact ⟨z,cal.sets _ hc _ hz,t,fun k => (top k).elim,fun _ => hz⟩
  · exact ⟨a,ha,(except_iff ma ma i).mpr (fun _ _ _ => rfl),fun k => (top k).elim,
      fun h => (e h).elim⟩

variable {p q r : M.obj}

theorem row_fill_iff (mp : M.Map p W V) (mq : M.Map q W V) (mr : M.Map r W V) :
    RowFill M V C i j p q r ↔ ∀ Y, M.mem Y W →
      Fill M V C i j (M.app p Y) (M.app q Y) (M.app r Y) := by
  refine ⟨fun h _ t => h _ _ _ _ (mp.2 _ t).2 (mq.2 _ t).2 (mr.2 _ t).2,?_⟩
  intro h Y a b z u v w
  rw [← map_at mp u,← map_at mq v,← map_at mr w]
  exact h _ (pair_domain mp u).1

theorem fill_frame (cal : Calculus M X V F) (hc : M.mem C F)
    (hi : M.mem i M.omega) (hj : M.mem j M.omega) (mp : M.Map p W V) (mq : M.Map q W V) :
    ∃ r, M.Map r W V ∧ RowFill M V C i j p q r := by
  obtain ⟨R,h⟩ := M.relate W V (push p (push q (push V (push C (push i (M.env j))))))
    (fun s => ∀ a b, M.atPair (s 2) (s 0) a → M.atPair (s 3) (s 0) b →
      Fill M (s 4) (s 5) (s 6) (s 7) a b (s 1))
    (by unfold Fill ExceptAt; sets16410)
  change M.Rel W V R (fun Y z => ∀ a b, M.atPair p Y a → M.atPair q Y b →
    Fill M V C i j a b z) at h
  obtain ⟨u,m,l⟩ := ZFCModel.select h (fun Y t => by
    obtain ⟨z,hz,b⟩ := fill_one cal hc hi hj (mp.2 _ t).1 (mq.2 _ t).1
    refine ⟨z,hz,?_⟩
    intro a c v w
    rw [← map_at mp v,← map_at mq w]
    exact b)
  exact ⟨u,m,(row_fill_iff mp mq m).mpr (fun _ t => l _ t _ _ (mp.2 _ t).2 (mq.2 _ t).2)⟩

theorem keep_frame (cal : Calculus M X V F) (mp : M.Map p W V) (mr : M.Map r W V)
    (hi : M.mem i M.omega) (u : RowFill M V V i i p p r) : p = r := by
  apply map_unique mp mr
  intro Y hy
  have m := (cal.space _).mp (mp.2 _ hy).1
  have n := (cal.space _).mp (mr.2 _ hy).1
  have a := (row_fill_iff mp mp mr).mp u _ hy
  apply map_unique m n
  intro j hj
  by_cases e : j = i
  · subst j
    exact a.2.1 rfl _ _ (m.2 _ hi).2 (n.2 _ hi).2
  exact (except_iff m n i).mp a.1 j hj e

end IU1796.History
