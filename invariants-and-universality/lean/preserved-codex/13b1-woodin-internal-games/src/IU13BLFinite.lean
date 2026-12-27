import IU13BLRead

/-! No standardness of omega is needed. The finite tuple lifting
induction is a definable induction in the extension itself. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {n W U R S A B D i j p s X N : M.obj}
open IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU13B1.SmallNames Emb.Eval
variable {E : ZFCModel.{0}} {e : Inclusion M E} {T Y Z L t y z : E.obj}
  {k r u x : M.obj}

theorem realizes_step (u : Tuples M n W U) (w : World E T (e.j W) Y)
    (m : E.Map t (e.j n) Y) (hs : M.mem s U) (ki : E.mem z (e.j n))
    (h : Realizes E T z (e.j s) t) :
    ∃ r, M.mem r U ∧ Realizes E T (E.succ z) (e.j r) t := by
  obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp ki
  obtain ⟨a,ma,v⟩ := (w _).mp (m.2 _ ki).1
  obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp ma
  obtain ⟨r,hr,d,g⟩ := u.2.2 _ hi _ hs _ hx
  refine ⟨_,hr,fun b hb => ?_⟩
  rcases (E.mem_succ _ _).mp hb with k|rfl
  · obtain ⟨a,c,d',p,j⟩ := h _ k
    obtain ⟨l,hl,rfl⟩ := (e.members _ _).mp k
    obtain ⟨x',_,z',e',_⟩ := Emb.Eval.old_edge e d'
    have ln' := (pair_domain (u.1 _ hs) z').1
    rw [e.inj _ _ e'] at ln'
    have ln := ln'
    rw [← from_edge (u.1 _ hs) ln d',d l ln (fun e' => not_self M _ (e' ▸ hl))] at j
    exact ⟨_,_,(e.graph _ _ _).mpr ((u.1 _ hr).2 _ ln).2,p,j⟩
  · refine ⟨_,_,(e.graph _ _ _).mpr ((u.1 _ hr).2 _ hi).2,(m.2 _ ki).2,?_⟩
    rwa [g]

theorem finite_tuple (u : Tuples M n W U) (w : World E T (e.j W) Y)
    (m : E.Map t (e.j n) Y) (hn : E.mem (e.j n) E.omega) :
    ∃ s, M.mem s U ∧ ReadsAs e T n s t := by
  let P := fun (v : ℕ → E.obj) => E.sub (v 0) (v 1) →
    ∃ x, E.mem x (v 2) ∧ Realizes E (v 3) (v 0) x (v 4)
  have h : E.D P := by
    unfold P
    apply ZFCModel.D.imp
    · unfold Sets.sub
      int16410
    apply ZFCModel.D.some
    exact (ZFCModel.D.atom E 0 3).both (dRealizes E 4 1 0 5)
  have body : ∀ k, E.mem k E.omega → E.sub k (e.j n) →
      ∃ x, E.mem x (e.j U) ∧ Realizes E T k x t := by
    refine E.induct (push (e.j n) (push (e.j U) (push T (E.env t)))) P h ?_ ?_
    · intro _
      obtain ⟨s,hs⟩ := u.2.1
      exact ⟨_,(e.mem _ _).mpr hs,fun i hi => (E.laws.empty_spec _ hi).elim⟩
    · intro k _ ih sub
      obtain ⟨x,hx,v⟩ := ih (fun _ q => sub _ (below_top q))
      obtain ⟨s,hs,rfl⟩ := (e.members _ _).mp hx
      obtain ⟨r,hr,d⟩ := realizes_step u w m hs (sub _ (at_top _ _)) v
      exact ⟨_,(e.mem _ _).mpr hr,d⟩
  obtain ⟨x,hx,r⟩ := body _ hn (fun _ p => p)
  obtain ⟨s,hs,rfl⟩ := (e.members _ _).mp hx
  exact ⟨_,hs,(real_iff (u.1 _ hs) m (fun _ p => p)).mp r⟩

end IU13B1.Large.Lift
