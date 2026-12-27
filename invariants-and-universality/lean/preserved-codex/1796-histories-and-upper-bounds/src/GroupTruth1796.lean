import ControlAtoms1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {d t r f V B F N W U : M.obj}

structure GroupWitness (d V B F N W U : M.obj) : Prop where
  histories : Histories G d V B F N
  controls : ControlAtoms G d V B
  witness : Witness M G.carrier V F N W U

theorem group_witness (gch : M.GCH) (d : M.obj) :
    ∃ V B F N W U, GroupWitness G d V B F N W U := by
  obtain ⟨V,v⟩ := M.map_space M.omega G.carrier
  obtain ⟨D,b,a,h⟩ := atomic_family G d v
  obtain ⟨E,e,c⟩ := controls_counted G d v
  obtain ⟨B,p,i,j⟩ := b.combine e
  obtain ⟨F,s,y,q⟩ := semantic_hull gch v ((omega_below M).mono p.2) (i _ a) p.1
  obtain ⟨N,n⟩ := alphabet M G.carrier F
  obtain ⟨W,U,w⟩ := witness q n ⟨G.id,G.unit_mem⟩
  exact ⟨V,B,F,N,W,U,⟨p,h.lift G i,s,q,y,n,n.size gch y⟩,fun x z => (c x z).lift j,w⟩

/-- Before taking the separated quotient. All equivalences use a
    single ultrafilter on one internal set of valuations. -/
structure RowTruth (d U r f : M.obj) : Prop where
  eq : ∀ i j, M.mem i M.K → M.mem j M.K →
    (M.app r i = M.app r j ↔
      Large M U (fun Y => M.app Y (M.app f i) = M.app Y (M.app f j)))
  unit : ∀ i, M.mem i M.K → (M.app r i = G.id ↔
      Large M U (fun Y => M.app Y (M.app f i) = G.id))
  inv : ∀ i j, M.mem i M.K → M.mem j M.K →
    (G.inverse (M.app r i) = M.app r j ↔
      Large M U (fun Y => G.inverse (M.app Y (M.app f i)) = M.app Y (M.app f j)))
  mul : ∀ i j k, M.mem i M.K → M.mem j M.K → M.mem k M.K →
    (G.prod (M.app r i) (M.app r j) = M.app r k ↔ Large M U (fun Y =>
      G.prod (M.app Y (M.app f i)) (M.app Y (M.app f j)) = M.app Y (M.app f k)))
  ball : ∀ i j, M.mem i M.K → M.mem j M.K → ∀ q : Radius M,
    (q.small d (M.app r i) (M.app r j) ↔ Large M U (fun Y =>
      q.small d (M.app Y (M.app f i)) (M.app Y (M.app f j))))
  control : ∀ i, M.mem i M.K → ∀ q s : Radius M,
    (Controls G d (M.app r i) q s ↔ Large M U (fun Y => Controls G d (M.app Y (M.app f i)) q s))

theorem GroupWitness.row (g : GroupWitness G d V B F N W U) (m : M.Map r M.K G.carrier)
    (n : Naming M F N r f) : RowTruth G d U r f := by
  have w := g.witness
  have a := g.histories.language.lift G g.histories.extendsAtoms
  exact ⟨fun _ _ i j => w.test m n i j j (P := fun x y _ => x = y) a.eq,
    fun _ i => w.test m n i i i (P := fun x _ _ => x = G.id) a.unit,
    fun _ _ i j => w.test m n i j j (P := fun x y _ => G.inverse x = y) a.inv,
    fun _ _ _ i j k => w.test m n i j k (P := fun x y z => G.prod x y = z) a.mul,
    fun _ _ i j q => w.test m n i j j (P := fun x y _ => q.small d x y) (a.ball q),
    fun _ i q s => w.test m n i i i (P := fun x _ _ => Controls G d x q s)
      ((g.controls q s).lift g.histories.extendsAtoms)⟩


theorem GroupWitness.modulus (g : GroupWitness G d V B F N W U) (a : LeftGauge G t d)
    {z : M.obj} (hz : M.mem z N) (q : Radius M) :
    ∃ b : Radius M, Large M U (fun Y => Controls G d (M.app Y z) q b) := by
  obtain ⟨r,i,m,hi,l⟩ := (g.histories.labels _).mp hz
  obtain ⟨f,n⟩ := g.histories.labels.name m
  have tr := g.row G m n
  obtain ⟨b,u⟩ := conjugacy G a (m.2 _ hi).1 q
  rw [← (n.2 _ hi).unique l]
  exact ⟨b,(tr.control _ hi q b).mp u⟩

end IU1796.History
