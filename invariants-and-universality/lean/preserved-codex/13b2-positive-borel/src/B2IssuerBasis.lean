import B2MovedRound
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

/-- Closure for internally finite powers of the critical point. -/
def seedClosed (V : ZFCModel.{0}) (κ A : V.obj) :=
  ∀ n D, V.mem n V.omega → IU13B1.Large.codes V n κ D →
    V.sub D A ∧ ∀ g, V.Map g D A → V.mem g A

theorem seedClosed.rank (l : Inaccessible V η) (w : levels V η W) (k : V.mem κ η) :
    seedClosed V κ (V.app W η) := by
  intro n D nw t
  have n₀ := w.ordinals l.1.1 (at_top _ _) _ (l.1.1.1 _ l.2.1 _ nw)
  have k₀ := w.ordinals l.1.1 (at_top _ _) _ k
  obtain ⟨P,p⟩ := V.cartesian n κ
  have b : V.mem D (V.app W η) := by
    apply rank_subset_mem w (rank_power_mem l w (column_product l w n₀ k₀ p))
    intro f x
    have m := (t _).mp x
    apply (V.laws.power_spec _ _).mpr
    intro z a
    obtain ⟨i,u,rfl⟩ := m.1 _ a
    exact (product_entry p _ _).mpr ⟨u,(m.2 _ u).1⟩
  refine ⟨w.trans l.1.1 (at_top _ _) _ b,?_⟩
  intro g m
  obtain ⟨X,y,h⟩ := rank_image_closed l w b m
  exact rank_map_mem l w b y (f := g) ⟨m.1,fun i a =>
    ⟨(h _).mpr ⟨i,a,(m.2 _ a).2⟩,(m.2 _ a).2⟩⟩

theorem issuedEdge.basis (a : issuedEdge V A T f)
    (ta : V.isTrans A) (tt : V.isTrans T) (m : V.Map f A T) (y : seedClosed V a.κ A) :
    ∃ G k, Elementary V T (V.app a.j A) k ∧
      (∀ t, V.mem t G ↔ V.mem t T ∧ V.mem (V.app k t) a.I) ∧
      V.Onto k G a.I ∧ NominalSpan V A T f G := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o,_⟩ := actual_aligned_chosen a.issuer ta tt m a.edge
  have c := o.seeds.coordinates
  refine actual_aligned_generators a.issuer o ta (fun s h =>
    (y _ _ (c.lengths.2 _ h).1 (c.stock _ h)).1) ?_
  intro s h u v
  have d := (o.diagrams.rows _ h).2
  obtain ⟨g,z,e⟩ := d.onto _ v
  exact ⟨g,(y _ _ (c.lengths.2 _ h).1 (c.stock _ h)).2 _ ((d.stock _).mp z),z,e⟩


end IU13B2.Dyadic.InternalTree.Loom
