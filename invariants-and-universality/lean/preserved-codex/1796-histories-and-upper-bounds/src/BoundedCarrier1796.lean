import FiniteLengths1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {Q R d σ f g W U A x y z V F N H : M.obj}

def StableScalars (M : ZFCModel.{0}) (R σ W A : M.obj) :=
  ∀ a x, M.mem a R → M.mem x A → ∃ z, M.mem z A ∧
    ∀ i, M.mem i W → M.app z i = joinVal M σ a (M.app x i)

theorem bounded_part (h : LengthRules G Q R d σ f g) (u : MaxFIP M W U)
    (a : Pointwise G W A) (t : StableScalars M R σ W A) :
    ∃ B, Pointwise G W B ∧ StableScalars M R σ W B ∧
      ∀ x, M.mem x B ↔ M.mem x A ∧ BoundedRow M U d x := by
  obtain ⟨B,k⟩ := M.cut A (push Q (push U (M.env d)))
    (fun s => BoundCode M (s 1) (s 2) (s 3) (s 0)) (by unfold BoundCode; sets16410)
  have v (x) : M.mem x B ↔ M.mem x A ∧ BoundedRow M U d x := (k _).trans
    (and_congr_right (fun hx => bound_iff h.add.1 u (a.map _ hx) h.norm))
  refine ⟨B,⟨fun _ e => a.map _ ((v _).mp e).1,?_,?_,?_⟩,?_,v⟩
  · obtain ⟨e,he,c⟩ := a.unit
    obtain ⟨r,j⟩ := ((h.line _).mp (h.norm.2 _ G.unit_mem).1).finite
    refine ⟨e,(v _).mpr ⟨he,r,W,u.top,?_⟩,c⟩
    intro i hi
    rw [c _ hi]
    exact j
  · intro x hx
    obtain ⟨hx',r,E,l,m⟩ := (v _).mp hx
    obtain ⟨y,hy,c⟩ := a.inverse x hx'
    refine ⟨y,(v _).mpr ⟨hy,r,E,l,?_⟩,c⟩
    intro i hi
    have j := u.sub l _ hi
    rw [c _ j,h.inv _ ((a.map _ hx').2 _ j).1]
    exact m _ hi
  · intro x y hx hy
    obtain ⟨e,b⟩ := (v _).mp hx
    obtain ⟨l,r⟩ := (v _).mp hy
    obtain ⟨z,hz,c⟩ := a.product _ _ e l
    exact ⟨z,(v _).mpr ⟨hz,b.add G h u (a.map _ e) (a.map _ l) r c⟩,c⟩
  · intro p x hp hx
    obtain ⟨e,b⟩ := (v _).mp hx
    obtain ⟨z,hz,c⟩ := t _ _ hp e
    exact ⟨z,(v _).mpr ⟨hz,b.scale G h u (a.map _ e) hp c⟩,c⟩

theorem LengthWitness.fixed (w : LengthWitness G R d σ V F N W U) (n : M.Map d G.carrier R)
    {r l i : M.obj} (m : M.Map r M.K G.carrier) (e : Naming M F N r l) (hi : M.mem i M.K) :
    Large M U (fun Y => M.app d (M.app Y (M.app l i)) = M.app d (M.app r i)) :=
  (w.witness.test m e hi hi hi (P := fun a _ _ => M.app d a = M.app d (M.app r i))
    (w.atoms.length _ (n.2 _ (m.2 _ hi).1).1)).mp rfl

theorem bounded_carrier (w : LengthWitness G R d σ V F N W U)
    (h : LengthRules G Q R d σ f g) :
    ∃ B, Pointwise G W B ∧ StableScalars M R σ W B ∧ M.AtMost B M.K ∧ Axes M W N B ∧
      ∀ x, M.mem x B → BoundedRow M U d x := by
  obtain ⟨H,m⟩ := frame_model w.witness w.formulas.le w.names
  obtain ⟨A,v,sz⟩ := m.values
  obtain ⟨_,r⟩ := w.reduct G
  have a := frame_algebra G r m v
  obtain ⟨B,b,t,k⟩ := bounded_part G h w.witness.ultra a
    (fun _ _ ha hx => w.scalar G m v h.scale ha hx)
  refine ⟨B,b,t,ZFCModel.trans (sub_bound (fun _ l => ((k _).mp l).1)) sz,?_,
    fun _ l => ((k _).mp l).2⟩
  intro z hz
  obtain ⟨x,hx,c⟩ := m.coordinate v hz
  obtain ⟨r,i,mr,hi,p⟩ := (w.witness.alphabet _).mp hz
  obtain ⟨l,e⟩ := w.witness.alphabet.name mr
  obtain ⟨D,d',j⟩ := w.fixed G h.norm mr e hi
  obtain ⟨s,m'⟩ := ((h.line _).mp (h.norm.2 _ (mr.2 _ hi).1).1).finite
  refine ⟨x,(k _).mpr ⟨hx,s,D,d',?_⟩,c⟩
  intro Y hy
  rw [c _ (w.witness.ultra.sub d' _ hy),p.unique (e.2 _ hi),j _ hy]
  exact m'

end IU1796.History
