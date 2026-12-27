import MomentLength1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D G : GroupCode M) {Q R S f g w T U p P a Z τ θ L V B d σ j b e : M.obj}

theorem MomentLength.axis (t : DirectStage D Q R S f g w P a Z τ θ L)
    (o : Exponent M Q R T U p f P) (m : MomentLength D Q R f P Z L B V e)
    (h : M.mem (recordAt G σ d) Z) (k : Axis D G Z (M.ordered σ d) j) :
    LinearCopy G D R σ τ d e j := by
  refine ⟨k.embedding,fun _ _ hu hx => axis_scale D G t.roster t.sum t.scales h k hu hx,?_⟩
  intro x hx
  have v := (k.embedding.1.1.2 _ hx).1
  obtain ⟨z,no⟩ := moment_axis D G o t.roster t.sum t.powers h k hx
  have l := (m.total.2 _ v).single o.add o.line (t.powers.map D v) h no
  have b := ((t.roster.read G).mp h).2.1.norm.norm
  exact o.injective _ _ (m.map.2 _ v).1 (b.2 _ hx).1 ((m.power _ v).trans (l.trans z))

/-- Every eligible space maps into the one finite-support sum,
    preserving the chosen length function and all scalar entries.
    No assertion about triangle inequalities between arbitrary
    unrelated vectors is made by this predicate. -/
def AllMomentCopies (Q R S f g w P a τ θ e : M.obj) :=
  ∀ (G : GroupCode M) σ α d, NormSpace G Q R f g w σ d → Definite G Q d →
    DensityLE G d M.K → MidpointLaw G d f P σ a → SignedAction G Q R S σ α →
    ∃ i, LinearCopy G D R σ τ d e i ∧ LinearCopy G D S α θ d e i ∧
      ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
        M.app e (difference D (M.app i x) (M.app i y)) = M.app d (difference G x y) ∧
        MidpointTest D e f P θ (M.ordered M.empty a) (M.app i x) (M.app i y)

theorem all_moment_copies (t : DirectStage D Q R S f g w P a Z τ θ L)
    (o : Exponent M Q R T U p f P) (s : SignedLine M Q R S) (ha : M.mem a R)
    (m : MomentLength D Q R f P Z L B V e) :
    AllMomentCopies D Q R S f g w P a τ θ e := by
  intro G σ α d n h k l r
  obtain ⟨J,ρ,u,i,j,_,v,_,z,y,_⟩ := t.receives G σ d n h k l
  have q := m.axis D J t o v y
  obtain ⟨x,b⟩ := z.comp J G D n.action q
  have e' := b.signed G D s r t.signed n.action
  exact ⟨x,b,e',fun _ _ hu hv => ⟨e'.distance G D hu hv,
    (mapped_pair D G r s e' ha f P hu hv).mpr (l _ _ hu hv)⟩⟩

end IU1796.History
