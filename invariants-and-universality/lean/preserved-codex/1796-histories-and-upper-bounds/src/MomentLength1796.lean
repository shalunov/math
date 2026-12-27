import TotalSingleton1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D G : GroupCode M) {Q R S f g w T U p P a Z τ θ L V B d σ j b e : M.obj}

def MomentTotal (Q R f Z L V : M.obj) :=
  M.Map V D.carrier R ∧ ∀ x, M.mem x D.carrier →
    Total M M.empty M.omega Z Q R f (M.app L x) (M.app V x)

theorem DirectStage.total (t : DirectStage D Q R S f g w P a Z τ θ L)
    (c : Coefficients M Q R f g w) : ∃ V, MomentTotal D Q R f Z L V := by
  obtain ⟨_,_,m⟩ := t.powers.table
  obtain ⟨_,h⟩ := M.relate D.carrier R
    (push M.empty (push M.omega (push Z (push Q (push R (push f (M.env L)))))))
    (fun s => ∃ b, M.atPair (s 8) (s 0) b ∧
      Total M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) b (s 1))
    (by apply IU16410.ZFCModel.D.some; apply IU16410.ZFCModel.D.both; apply IU16410.ZFCModel.D.atPair; apply dTotal)
  change M.Rel D.carrier R _ (fun x y => ∃ b, M.atPair L x b ∧
    Total M M.empty M.omega Z Q R f b y) at h
  obtain ⟨V,v,r⟩ := ZFCModel.select h (fun x hx => by
    obtain ⟨_,s,j',_⟩ := t.support _ hx
    obtain ⟨z,hz,k⟩ := finite_total c.add c.line (t.powers.map D hx) s j'
    exact ⟨z,hz,_,(m.2 _ hx).2,k⟩)
  refine ⟨V,v,?_⟩
  intro x hx
  obtain ⟨y,k,l⟩ := r _ hx
  rw [map_at m k]
  exact l

structure MomentLength (Q R f P Z L B V e : M.obj) : Prop where
  inverse : RootGraph M R P B
  total : MomentTotal D Q R f Z L V
  map : M.Map e D.carrier R
  read : ∀ x, M.mem x D.carrier → M.app e x = M.app B (M.app V x)
  power : ∀ x, M.mem x D.carrier → M.app P (M.app e x) = M.app V x
  zero : ∀ x, M.mem x D.carrier → (M.app e x = Q ↔ x = D.id)

theorem moment_length (t : DirectStage D Q R S f g w P a Z τ θ L)
    (c : Coefficients M Q R f g w) (h : Exponent M Q R T U p f P) :
    ∃ B V e, MomentLength D Q R f P Z L B V e := by
  obtain ⟨B,k⟩ := h.root
  obtain ⟨V,m⟩ := t.total D c
  obtain ⟨e,n,r⟩ := post m.1 k.1
  have pow (x) (hx : M.mem x D.carrier) : M.app P (M.app e x) = M.app V x := by
    rw [r _ hx,(k.2.1 _ (m.1.2 _ hx).1).1]
  refine ⟨B,V,e,k,m,n,r,pow,?_⟩
  intro x hx
  obtain ⟨Y,s,_,j'⟩ := t.support _ hx
  have val := (m.2 _ hx).zero c.add c.line (t.powers.map D hx)
  constructor
  · intro l
    have k' := val.mp ((pow _ hx).symm.trans (by rw [l,h.zero]))
    apply j'.mp
    apply M.laws.ext
    intro i
    rw [s]
    exact ⟨fun v => (v.2 (k' _ v.1)).elim,fun v => (M.laws.empty_spec _ v).elim⟩
  · intro l
    apply h.nonzero (n.2 _ hx).1
    rw [pow _ hx]
    exact val.mpr (fun i hi => Classical.byContradiction
      (fun bad => M.laws.empty_spec _ (j'.mpr l ▸ (s _).mpr ⟨hi,bad⟩)))

end IU1796.History
