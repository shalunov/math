import ElementaryFrames1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {V F N W U H p i j y : M.obj}

def Value (M : ZFCModel.{0}) (p i y : M.obj) :=
  ∀ Y a x, M.atPair p Y a → M.atPair y Y x → M.atPair a i x

theorem value_iff (cal : Calculus M X V F) (mp : M.Map p W V) (hi : M.mem i M.omega)
    (my' : M.Map y W X) :
    Value M p i y ↔ ∀ Y, M.mem Y W → M.app y Y = M.app (M.app p Y) i := by
  constructor
  · intro e Y hy
    exact (map_at ((cal.space _).mp (mp.2 _ hy).1)
      (e _ _ _ (mp.2 _ hy).2 (my'.2 _ hy).2)).symm
  · intro e Y a x l k
    have hy := (pair_domain mp l).1
    rw [← map_at mp l,← map_at my' k,e _ hy]
    exact (((cal.space _).mp (mp.2 _ hy).1).2 _ hi).2

theorem take_value (cal : Calculus M X V F) (mp : M.Map p W V) (hi : M.mem i M.omega) :
    ∃ y, M.Map y W X ∧ Value M p i y := by
  obtain ⟨R,r⟩ := M.relate W X (push p (M.env i))
    (fun s => ∃ a, M.atPair (s 2) (s 0) a ∧ M.atPair a (s 3) (s 1)) (by sets16410)
  change M.Rel W X R (fun Y x => ∃ a, M.atPair p Y a ∧ M.atPair a i x) at r
  obtain ⟨y,m,e⟩ := ZFCModel.select r (fun _ h => by
    have a := mp.2 _ h
    have t := ((cal.space _).mp a.1).2 _ hi
    exact ⟨_,t.1,_,a.2,t.2⟩)
  refine ⟨y,m,(value_iff cal mp hi m).mpr ?_⟩
  intro Y h
  obtain ⟨a,b,c⟩ := e _ h
  rw [map_at mp b]
  exact (map_at ((cal.space _).mp (pair_domain mp b).2) c).symm

def Values (M : ZFCModel.{0}) (X W H A : M.obj) :=
  ∀ y, M.mem y A ↔ M.Map y W X ∧ ∃ p i, M.mem p H ∧ M.mem i M.omega ∧ Value M p i y

theorem FrameModel.values (m : FrameModel M X V F N W U H) :
    ∃ A, Values M X W H A ∧ M.AtMost A M.K := by
  obtain ⟨S,s⟩ := M.map_space W X
  obtain ⟨A,a⟩ := M.cut S (push H (M.env M.omega))
    (fun t => ∃ p i, M.mem p (t 1) ∧ M.mem i (t 2) ∧ Value M p i (t 0))
    (by unfold Value; sets16410)
  have h : Values M X W H A := fun _ => (a _).trans (and_congr (s _) Iff.rfl)
  obtain ⟨P,t⟩ := M.cartesian H M.omega
  obtain ⟨R,r⟩ := M.relate A P (M.env A)
    (fun b => ∃ p i, b 1 = M.ordered p i ∧ Value M p i (b 0)) (by unfold Value; sets16410)
  change M.Rel A P R (fun y u => ∃ p i, u = M.ordered p i ∧ Value M p i y) at r
  refine ⟨A,h,ZFCModel.trans (disjoint_codes r ?_ ?_)
    (prod_size M.laws.K_spec.1 t m.small (omega_le M.laws.K_spec.1))⟩
  · intro y hy
    obtain ⟨p,i,hp,hi,v⟩ := ((h _).mp hy).2
    exact ⟨_,prod_hit t hp hi,p,i,rfl,v⟩
  · rintro x y u hx hy hu ⟨p,i,rfl,v⟩ ⟨q,j,e,g⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    obtain ⟨_,_,hp,hi,eq⟩ := (t _).mp hu
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    have mx := ((h _).mp hx).1
    have my' := ((h _).mp hy).1
    have c := m.witness.calculus
    exact map_unique mx my' (fun _ a => ((value_iff c (m.frame _ hp) hi mx).mp v _ a).trans
      ((value_iff c (m.frame _ hp) hi my').mp g _ a).symm)

variable {A : M.obj}

theorem FrameModel.assign (m : FrameModel M X V F N W U H) (v : Values M X W H A)
    (hp : M.mem p H) (hi : M.mem i M.omega) (hy : M.mem y A) :
    ∃ q, M.mem q H ∧ ∀ Y, M.mem Y W →
      M.app (M.app q Y) i = M.app y Y ∧
      ∀ j, M.mem j M.omega → j ≠ i → M.app (M.app q Y) j = M.app (M.app p Y) j := by
  obtain ⟨my',r,j,hr,hj,d⟩ := (v _).mp hy
  have c := m.witness.calculus
  obtain ⟨q,hq,t⟩ := m.closed _ _ _ _ _ c.top hi hj hp hr
  have mp := m.frame _ hp
  have mr := m.frame _ hr
  have mq := m.frame _ hq
  refine ⟨q,hq,fun Y h => ?_⟩
  have s := (row_fill_iff mp mr mq).mp t Y h
  have a := (c.space _).mp (mr.2 _ h).1
  have b := (c.space _).mp (mq.2 _ h).1
  exact ⟨(s.2.1 rfl _ _ (a.2 _ hj).2 (b.2 _ hi).2).symm.trans
      ((value_iff c mr hj my').mp d _ h).symm,
    fun _ l n => ((except_iff ((c.space _).mp (mp.2 _ h).1) b _).mp s.1 _ l n).symm⟩

end IU1796.History
