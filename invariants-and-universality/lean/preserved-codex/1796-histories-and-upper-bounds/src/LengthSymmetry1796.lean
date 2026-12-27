import AllMomentCopies1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D : GroupCode M) {Q R S f g w P a Z τ θ L V B e : M.obj}

theorem row_retract {A F : M.obj} (h : M.Map L A F) :
    ∃ k, M.Map k A A ∧ (∀ x, M.mem x A → M.app L (M.app k x) = M.app L x) ∧
      (∀ x y, M.mem x A → M.mem y A → M.app L x = M.app L y → M.app k x = M.app k y) := by
  obtain ⟨Y,v⟩ := M.cut F (M.env L) (fun s => ∃ x, M.atPair (s 1) x (s 0)) (by sets16410)
  change ∀ t, M.mem t Y ↔ M.mem t F ∧ ∃ x, M.atPair L x t at v
  obtain ⟨_,l⟩ := M.relate Y A (M.env L) (fun s => M.atPair (s 2) (s 1) (s 0)) (by sets16410)
  change M.Rel Y A _ (fun t x => M.atPair L x t) at l
  obtain ⟨i,p,s⟩ := ZFCModel.select l (fun t ht => by
    obtain ⟨x,g⟩ := ((v _).mp ht).2
    exact ⟨x,(pair_domain h g).1,g⟩)
  have m : M.Map L A Y := ⟨h.1,fun _ hx =>
    ⟨(v _).mpr ⟨(h.2 _ hx).1,_,(h.2 _ hx).2⟩,(h.2 _ hx).2⟩⟩
  obtain ⟨k,u,t⟩ := post m p
  refine ⟨k,u,fun _ hx => ?_,fun _ _ hx hy o => ?_⟩
  · rw [t _ hx,map_at h (s _ (m.2 _ hx).1)]
  · rw [t _ hx,t _ hy,o]

theorem DirectStage.symmetric_rows (t : DirectStage D Q R S f g w P a Z τ θ L)
    {x} (hx : M.mem x D.carrier) : M.app L (D.inverse x) = M.app L x := by
  have iy := inverse_mem D hx
  apply M.map_ext (t.powers.map D iy) (t.powers.map D hx)
  intro i hi
  obtain ⟨J,ρ,d,rfl,_,n,_⟩ := (t.roster _).mp hi
  rw [t.powers.read _ iy _ _ _ hi,t.powers.read _ hx _ _ _ hi]
  unfold recordAt
  rw [t.sum.inverse _ hx _ _ hi,n.norm.symm _ (((t.sum.sections _).mp hx).2.1 J _ hi)]

theorem consistent_length (t : DirectStage D Q R S f g w P a Z τ θ L)
    (m : MomentLength D Q R f P Z L B V e) :
    ∃ v d, MomentLength D Q R f P Z L B v d ∧
      (∀ x y, M.mem x D.carrier → M.mem y D.carrier → M.app L x = M.app L y →
        M.app v x = M.app v y ∧ M.app d x = M.app d y) ∧
      ∀ x, M.mem x D.carrier → M.app d (D.inverse x) = M.app d x := by
  obtain ⟨_,_,h⟩ := t.powers.table
  obtain ⟨k,u,s,w'⟩ := row_retract h
  obtain ⟨v,mv,r⟩ := post u m.total.1
  obtain ⟨d,md,l⟩ := post u m.map
  have same (x y) (hx : M.mem x D.carrier) (hy : M.mem y D.carrier) (o : M.app L x = M.app L y) :
      M.app v x = M.app v y ∧ M.app d x = M.app d y := by
    rw [r _ hx,r _ hy,l _ hx,l _ hy,w' _ _ hx hy o]
    exact ⟨rfl,rfl⟩
  refine ⟨v,d,⟨m.inverse,⟨mv,?_⟩,md,?_,?_,?_⟩,same,fun _ hx =>
    (same _ _ (inverse_mem D hx) hx (t.symmetric_rows D hx)).2⟩
  · intro x hx
    rw [r _ hx,← s _ hx]
    exact m.total.2 _ (u.2 _ hx).1
  · intro x hx
    rw [r _ hx,l _ hx,m.read _ (u.2 _ hx).1]
  · intro x hx
    rw [r _ hx,l _ hx,m.power _ (u.2 _ hx).1]
  · intro x hx
    have y := (u.2 _ hx).1
    obtain ⟨Y,g',_,i⟩ := t.support x hx
    obtain ⟨A,j,_,q⟩ := t.support _ y
    rw [s _ hx] at j
    have eq := M.laws.ext A Y (fun z => (j z).trans (g' z).symm)
    rw [l _ hx,m.zero _ y,← q,eq,i]

end IU1796.History
