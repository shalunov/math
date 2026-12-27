import FrameValues1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {V F N W U H A p i x y : M.obj}

theorem FrameModel.compute (m : FrameModel M X V F N W U H) (v : Values M X W H A)
    (hp : M.mem p H) (hi : M.mem i M.omega) (op : M.obj → M.obj)
    (decl : Defines M F V (fun a => M.app a i = op a))
    (closed : ∀ a, M.mem a V → M.mem (op a) X)
    (locality : ∀ a b, M.mem a V → M.mem b V → ExceptAt M i a b → op a = op b) :
    ∃ x, M.mem x A ∧ ∀ Y, M.mem Y W → M.app x Y = op (M.app p Y) := by
  obtain ⟨C,hc,d⟩ := decl
  have cal := m.witness.calculus
  obtain ⟨q,hq,l⟩ := m.closed _ _ _ _ _ hc hi hi hp hp
  have mp := m.frame _ hp
  have mq := m.frame _ hq
  obtain ⟨x,u,e⟩ := take_value cal mq hi
  refine ⟨x,(v _).mpr ⟨u,_,_,hq,hi,e⟩,fun Y hy => ?_⟩
  have a := (mp.2 _ hy).1
  have b := (mq.2 _ hy).1
  have r := (row_fill_iff mp mp mq).mp l _ hy
  have ma := (cal.space _).mp a
  obtain ⟨z,n,g⟩ := change_one ma (closed _ a) i
  have hz := (cal.space _).mpr n
  have diff := (except_iff ma n i).mpr (fun _ h t => ((g _ h).2 t).symm)
  have term := ((d _).mp (r.2.2 ⟨z,(d _).mpr ⟨hz,((g _ hi).1 rfl).trans
    (locality _ _ a hz diff)⟩,diff⟩)).2
  exact ((value_iff cal mq hi u).mp e _ hy).trans (term.trans (locality _ _ a b r.1).symm)

theorem FrameModel.coordinate (m : FrameModel M X V F N W U H) (v : Values M X W H A)
    {z : M.obj} (hz : M.mem z N) :
    ∃ x, M.mem x A ∧ ∀ Y, M.mem Y W → M.app x Y = M.app Y z := by
  obtain ⟨p,hp,c⟩ := m.columns _ hz
  have r := m.frame _ hp
  have a := m.witness.calculus
  have i := M.laws.infinity.1.1
  obtain ⟨x,u,e⟩ := take_value a r i
  exact ⟨x,(v _).mpr ⟨u,_,_,hp,i,e⟩,fun _ h =>
    ((value_iff a r i u).mp e _ h).trans ((column_iff a m.witness.space hz r).mp c _ h _ i)⟩

variable (G : GroupCode M) {d B : M.obj}

structure Pointwise (W A : M.obj) : Prop where
  map : ∀ x, M.mem x A → M.Map x W G.carrier
  unit : ∃ e, M.mem e A ∧ ∀ Y, M.mem Y W → M.app e Y = G.id
  inverse : ∀ x, M.mem x A → ∃ u, M.mem u A ∧ ∀ Y, M.mem Y W →
    M.app u Y = G.inverse (M.app x Y)
  product : ∀ x y, M.mem x A → M.mem y A → ∃ u, M.mem u A ∧ ∀ Y, M.mem Y W →
    M.app u Y = G.prod (M.app x Y) (M.app y Y)

theorem frame_algebra (g : GroupWitness G d V B F N W U)
    (m : FrameModel M G.carrier V F N W U H) (v : Values M G.carrier W H A) :
    Pointwise G W A := by
  have o := M.laws.infinity.1.1
  have j : M.mem M.one M.omega := M.laws.infinity.1.2 _ o
  have k : M.mem M.two M.omega := M.laws.infinity.1.2 _ j
  have eo : M.empty ≠ M.one := Ne.symm (M.succ_ne _)
  have et : M.empty ≠ M.two := Ne.symm (M.succ_ne _)
  have ot : M.one ≠ M.two := fun h => M.succ_ne _ (M.succ_inj j o h.symm)
  have c := g.histories.calculus
  have a := g.histories.language.lift G g.histories.extendsAtoms
  obtain ⟨_,mr,_⟩ := constant_graph M.K G.unit_mem
  obtain ⟨_,n⟩ := g.histories.labels.name mr
  obtain ⟨p,hp,_⟩ := m.columns _ (n.1.2 _ (omega_lt_K M)).1
  refine ⟨fun _ h => ((v _).mp h).1,?_,?_,?_⟩
  · exact m.compute v hp o (fun _ => G.id) a.unit (fun _ _ => G.unit_mem) (fun _ _ _ _ _ => rfl)
  · intro x hx
    obtain ⟨q,hq,u⟩ := m.assign v hp o hx
    obtain ⟨z,hz,t⟩ := m.compute v hq j (fun r => G.inverse (M.app r M.empty))
      (a.inv.congr (fun _ _ => eq_comm))
      (fun _ h => inverse_mem G (((c.space _).mp h).2 _ o).1)
      (fun _ _ l b e => congrArg G.inverse
        ((except_iff ((c.space _).mp l) ((c.space _).mp b) _).mp e _ o eo))
    exact ⟨z,hz,fun _ h => (t _ h).trans (congrArg G.inverse (u _ h).1)⟩
  · intro x y hx hy
    obtain ⟨q,hq,u⟩ := m.assign v hp o hx
    obtain ⟨r,hr,s⟩ := m.assign v hq j hy
    obtain ⟨z,hz,t⟩ := m.compute v hr k (fun b => G.prod (M.app b M.empty) (M.app b M.one))
      (a.mul.congr (fun _ _ => eq_comm))
      (fun _ h => product_mem G (((c.space _).mp h).2 _ o).1 (((c.space _).mp h).2 _ j).1)
      (by
        intro b l e h y
        have a' := (except_iff ((c.space _).mp e) ((c.space _).mp h) _).mp y
        rw [a' _ o et,a' _ j ot])
    refine ⟨z,hz,fun Y h => ?_⟩
    have l := t Y h
    change M.app z Y = G.prod (M.app (M.app r Y) M.empty) (M.app (M.app r Y) M.one) at l
    rw [l,(s _ h).2 _ o eo,(u _ h).1,(s _ h).1]

end IU1796.History
