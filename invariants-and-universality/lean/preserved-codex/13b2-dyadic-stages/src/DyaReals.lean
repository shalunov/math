import DyaFusion
/-! No new real for the actual valuation on arbitrary hereditary names. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}


variable {G : Set V.obj}

theorem no_new_real (g : Generic (first V) G) (τ : V.obj)
    (h : (Ext g).sub (g.name τ) (Ext g).omega) :
    ∃ x, V.mem x (C V) ∧ ck g x = g.name τ := by
  obtain ⟨W,f,m,c⟩ := labels V V.omega
  obtain ⟨R,hR⟩ := V.relate V.omega (pres V).carrier
    (push f (push (pres V).edges (V.env τ)))
    (fun s => ∃ u, V.atPair (s 2) (s 0) u ∧ Belongs V (s 3) (s 1) u (s 4))
    (by apply D.some; apply D.both; apply D.atPair; apply dBelongs)
  change V.Rel V.omega (pres V).carrier R (fun i p => ∃ u, V.atPair f i u ∧
    Belongs V (pres V).edges p u τ) at hR
  have digit (i) (hi : V.mem i V.omega) :
      (Ext g).mem (ck g i) (g.name τ) ↔ ∃ p ∈ G, V.atPair R i p := by
    change g.mem (check (pres V) g i) (g.name τ) ↔ _
    rw [check_eq (pres V) g (c i hi)]
    have t : g.mem (g.name (V.app f i)) (g.name τ) ↔
        ∃ p ∈ G, Belongs V (pres V).edges p (V.app f i) τ :=
      satisfaction (pres V) g (.mem 0 1) (push (V.app f i) (V.env τ))
    apply t.trans
    refine exists_congr fun p => and_congr_right fun gp => ?_
    apply Iff.trans _ (hR.2 _ _ hi (((pres V).valid _).mpr (g.valid p gp))).symm
    exact ⟨fun b => ⟨_,(m.2 _ hi).2,b⟩,fun ⟨u,e,b⟩ => by rw [map_at m e];exact b⟩
  obtain ⟨p,_,all⟩ := simultaneous g R
  obtain ⟨x,hx⟩ := V.cut V.omega (push (pres V).edges (push p (V.env R)))
    (fun s => ∃ r, V.atPair (s 1) (s 2) r ∧ V.atPair (s 3) (s 0) r) (by int16410)
  have hx' : V.mem x (C V) := (V.laws.power_spec _ _).mpr fun i t => ((hx i).mp t).1
  refine ⟨x,hx',?_⟩
  apply (Ext g).laws.ext
  intro y
  constructor
  · intro e
    obtain ⟨i,t,rfl⟩ := (old_members (pres V) g x y).mp e
    obtain ⟨hi,b⟩ := (hx _).mp t
    exact (digit i hi).mpr ((all i hi).mpr b)
  · intro e
    obtain ⟨i,hi,rfl⟩ := (old_members (pres V) g V.omega y).mp (h y e)
    exact (old_iff (pres V) g _ _).mpr ((hx i).mpr ⟨hi,(all i hi).mp ((digit i hi).mp e)⟩)

theorem real_space (g : Generic (first V) G) : ck g (C V) = C (Ext g) := by
  apply (Ext g).laws.ext
  intro z
  apply Iff.trans (old_members (pres V) g (C V) z)
  apply Iff.trans _ ((Ext g).laws.power_spec (Ext g).omega _).symm
  constructor
  · rintro ⟨x,hx,rfl⟩ y m
    obtain ⟨u,t,rfl⟩ := (old_members (pres V) g x y).mp m
    exact (old_iff (pres V) g _ _).mpr ((V.laws.power_spec _ _).mp hx u t)
  · intro h
    obtain ⟨τ,rfl⟩ := as_name g z
    exact no_new_real g τ h

theorem real_assignment (g : Generic (first V) G) :
    (Ext g).Map (F g) (C (Ext g)) (C (Ext g)) := by
  have e : (C (Ext g) : (Ext g).obj) = ck g (C V) := (real_space g).symm
  rw [e]
  exact f_total g

theorem all_reals_old (g : Generic (first V) G) {x : (Ext g).obj} (hx : (Ext g).mem x (C (Ext g))) :
    ∃ y, V.mem y (C V) ∧ ck g y = x := by
  obtain ⟨τ,rfl⟩ := as_name g x
  exact no_new_real g τ (((Ext g).laws.power_spec _ _).mp hx)

end IU13B2.Dyadic
