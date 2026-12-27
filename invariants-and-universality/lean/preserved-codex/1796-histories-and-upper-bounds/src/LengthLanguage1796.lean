import SmallSections1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {R d σ B V F N W U : M.obj}

def Action (R σ : M.obj) :=
  ∃ P, M.Product R G.carrier P ∧ M.Map σ P G.carrier

theorem Action.mem (s : Action G R σ) {a x : M.obj} (ha : M.mem a R) (hx : M.mem x G.carrier) :
    M.mem (joinVal M σ a x) G.carrier := by
  obtain ⟨_,p,m⟩ := s
  exact (m.2 _ (prod_hit p ha hx)).1

structure LengthAtoms (R d σ V B : M.obj) : Prop where
  group : Atoms G M.empty V B
  length : ∀ a, M.mem a R → Defines M B V (fun v => M.app d (M.app v M.empty) = a)
  action : ∀ a, M.mem a R →
    Defines M B V (fun v => joinVal M σ a (M.app v M.empty) = M.app v M.one)

theorem length_atoms (v : ∀ x, M.mem x V ↔ M.Map x M.omega G.carrier)
    (h : Below M R) (n : M.Map d G.carrier R) (s : Action G R σ) :
    ∃ B, Below M B ∧ M.sub B (M.power V) ∧ M.mem V B ∧ LengthAtoms G R d σ V B := by
  obtain ⟨A,a,z,g⟩ := atomic_family G M.empty v
  obtain ⟨L,l⟩ := M.relate R V (push M.empty (M.env d))
    (fun t => ∃ y, M.atPair (t 1) (t 2) y ∧ M.atPair (t 3) y (t 0)) (by sets16410)
  change M.Rel R V L (fun b x => ∃ y, M.atPair x M.empty y ∧ M.atPair d y b) at l
  obtain ⟨P,p⟩ := M.relate R V (push M.empty (push M.one (M.env σ)))
    (fun t => ∃ y u w, M.atPair (t 1) (t 2) y ∧ M.atPair (t 1) (t 3) u ∧
       w = M.ordered (t 0) y ∧ M.atPair (t 4) w u) (by sets16410)
  change M.Rel R V P (fun b x => ∃ y u w, M.atPair x M.empty y ∧ M.atPair x M.one u ∧
    w = M.ordered b y ∧ M.atPair σ w u) at p
  obtain ⟨D,b,i,e⟩ := sections h l
  obtain ⟨E,c,j,t⟩ := sections h p
  obtain ⟨Y,m,k,r,o⟩ := b.combine c i j
  obtain ⟨H,f,q,u,w⟩ := ((omega_below M).mono a.2).combine m a.1 k
  refine ⟨H,f,q,u _ z,g.lift G u,?_,?_⟩
  · intro y hy
    apply ((e _ hy).lift (D := H) (fun _ l => w _ (r _ l))).congr
    intro x hx
    have mx := (v _).mp hx
    constructor
    · rintro ⟨a,mx',da⟩
      rw [map_at mx mx']
      exact map_at n da
    · intro k'
      exact ⟨_,(mx.2 _ M.laws.infinity.1.1).2,k' ▸ (n.2 _ (mx.2 _ M.laws.infinity.1.1).1).2⟩
  · intro y hy
    apply ((t _ hy).lift (D := H) (fun _ l => w _ (o _ l))).congr
    intro x hx
    obtain ⟨_,d',g'⟩ := s
    have mx := (v _).mp hx
    constructor
    · rintro ⟨a',b',_,ha,hb,rfl,da⟩
      rw [map_at mx ha,map_at mx hb]
      exact map_at g' da
    · intro h'
      have k' := mx.2 _ M.laws.infinity.1.1
      unfold joinVal at h'
      exact ⟨_,_,_,k'.2,(mx.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)).2,
        rfl,h' ▸ (g'.2 _ (prod_hit d' hy k'.1)).2⟩

structure LengthWitness (R d σ V F N W U : M.obj) : Prop where
  witness : Witness M G.carrier V F N W U
  atoms : LengthAtoms G R d σ V F
  names : M.AtMost N M.K
  formulas : Below M F

theorem length_witness (gch : M.GCH) (h : Below M R) (n : M.Map d G.carrier R)
    (s : Action G R σ) : ∃ V F N W U, LengthWitness G R d σ V F N W U := by
  obtain ⟨V,v⟩ := M.map_space M.omega G.carrier
  obtain ⟨B,b,y,z,a⟩ := length_atoms G v h n s
  obtain ⟨F,j,k,c⟩ := semantic_hull gch v b z y
  obtain ⟨N,t⟩ := alphabet M G.carrier F
  obtain ⟨W,U,w⟩ := witness c t ⟨G.id,G.unit_mem⟩
  exact ⟨V,F,N,W,U,w,⟨a.group.lift G j,fun _ e => (a.length _ e).lift j,
    fun _ e => (a.action _ e).lift j⟩,t.size gch k,k⟩

end IU1796.History
