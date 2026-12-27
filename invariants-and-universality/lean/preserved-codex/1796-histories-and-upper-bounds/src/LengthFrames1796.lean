import LengthLanguage1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {P : M.obj → Prop} {V F B D : M.obj}

theorem Defines.meet (a : Defines M B V P) (b : Defines M F V P)
    (h : ∀ x, M.mem x D ↔ M.mem x B ∧ M.mem x F) : Defines M D V P := by
  obtain ⟨x,hx,u⟩ := a
  obtain ⟨y,hy,v⟩ := b
  have e := M.laws.ext x y (fun z => (u z).trans (v z).symm)
  subst y
  exact ⟨x,(h _).mpr ⟨hx,hy⟩,u⟩

variable (G : GroupCode M) {R d σ N W U H A : M.obj}

/-- Take the counted group reduct of the enriched language. Its extra
    binary predicate is empty. Lengths and actions remain in F. -/
theorem LengthWitness.reduct (h : LengthWitness G R d σ V F N W U) :
    ∃ B, GroupWitness G M.empty V B F N W U := by
  have m := h.witness
  obtain ⟨E,a,k,g⟩ := atomic_family G M.empty m.calculus.space
  obtain ⟨D,j⟩ := M.cut E (M.env F) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  change ∀ x, M.mem x D ↔ M.mem x E ∧ M.mem x F at j
  have sub : M.sub D E := fun _ t => ((j _).mp t).1
  have l := h.atoms.group
  have b : Atoms G M.empty V D :=
    ⟨g.eq.meet l.eq j,g.unit.meet l.unit j,g.inv.meet l.inv j,g.mul.meet l.mul j,
      fun u => (g.ball u).meet (l.ball u) j⟩
  refine ⟨D,⟨⟨fun _ q => a.1 _ (sub _ q),ZFCModel.trans (sub_bound sub) a.2⟩,b,
    fun _ t => ((j _).mp t).2,m.calculus,h.formulas,m.alphabet,h.names⟩,?_,m⟩
  intro q r
  refine ⟨V,(j _).mpr ⟨k,m.calculus.top⟩,fun _ => ⟨fun hv => ⟨hv,?_⟩,And.left⟩⟩
  intro x _ e
  obtain ⟨_,_,a'⟩ := test_iff.mpr e
  exact (M.laws.empty_spec _ a').elim

theorem LengthWitness.scalar (g : LengthWitness G R d σ V F N W U)
    (m : FrameModel M G.carrier V F N W U H) (v : Values M G.carrier W H A)
    (s : Action G R σ) {a x : M.obj} (ha : M.mem a R) (hx : M.mem x A) :
    ∃ z, M.mem z A ∧ ∀ Y, M.mem Y W → M.app z Y = joinVal M σ a (M.app x Y) := by
  have o := M.laws.infinity.1.1
  have j : M.mem M.one M.omega := M.laws.infinity.1.2 _ o
  have eo : M.empty ≠ M.one := Ne.symm (M.succ_ne _)
  have c := g.witness.calculus
  obtain ⟨_,p,i,hp,_,_⟩ := (v _).mp hx
  obtain ⟨q,hq,u⟩ := m.assign v hp o hx
  obtain ⟨z,hz,t⟩ := m.compute v hq j (fun r => joinVal M σ a (M.app r M.empty))
    ((g.atoms.action _ ha).congr (fun _ _ => eq_comm))
    (fun _ h => s.mem G ha (((c.space _).mp h).2 _ o).1)
    (fun _ _ l b e => congrArg (joinVal M σ a)
      ((except_iff ((c.space _).mp l) ((c.space _).mp b) _).mp e _ o eo))
  exact ⟨z,hz,fun _ h => (t _ h).trans (congrArg (joinVal M σ a) (u _ h).1)⟩

end IU1796.History
