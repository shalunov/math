import B2ShiftSmallTables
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
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

/-- Changing the predecessor alone leaves the complete two tables
    and the two stocks of finite words unchanged. -/
theorem localMove.sameExtender (a : localMove V δ W H κ ℓ θ R Y j A)
    (b : localMove V δ W H κ ℓ θ R Y j B) :
    b.I = a.I ∧ b.K = a.K ∧ b.E₁ = a.E₁ ∧ b.E₂ = a.E₂ := by
  have i := V.laws.ext b.I a.I fun z => (b.edge.labels z).trans (a.edge.labels z).symm
  have k := V.laws.ext b.K a.K fun z => (b.edge.tuples z).trans (a.edge.tuples z).symm
  have z := V.laws.ext b.Z a.Z (fun u => by rw [b.edge.sourcePairs,a.edge.sourcePairs,k])
  have p := V.laws.ext b.V₀ a.V₀ (fun u => by rw [b.edge.targetPairs,a.edge.targetPairs,i])
  have m := b.edge.table
  have n := b.edge.table₂
  rw [i,k] at m
  rw [z,p] at n
  refine ⟨i,k,V.map_ext m a.edge.table ?_,V.map_ext n a.edge.table₂ ?_⟩
  · intro C cc
    have sub := (V.laws.power_spec _ _).mp cc
    apply V.laws.ext
    intro u
    rw [b.edge.read₁ _ _ (k.symm ▸ sub),a.edge.read₁ _ _ sub,i]
  intro C cc
  have sub := (V.laws.power_spec _ _).mp cc
  apply V.laws.ext
  intro u
  rw [b.edge.read₂ _ _ (z.symm ▸ sub),a.edge.read₂ _ _ sub,p]

/-- The predecessor acts on functions. At each accepted partial
    representative its literal image is composition on the output. -/
theorem liftPartial (p : Elementary V A B π) (ta : V.isTrans A) (tb : V.isTrans B)
    (g : V.Map f D A) (old : V.mem f A) (dd : V.mem D A) (atD : V.app π D = D)
    (onD : ∀ z, V.mem z D → V.app π z = z) :
    V.Map (V.app π f) D B ∧ SeedPullFunc V f π (V.app π f) := by
  have graph i (u : V.mem i D) :
      V.atPair (V.app π f) i (V.app π (V.app f i)) := by
    have q := elementary_atPair_image p ta tb old (ta _ dd _ u) (g.2 _ u).1 (g.2 _ u).2
    rwa [onD _ u] at q
  have m : V.Map (V.app π f) D B := by
    have src : tupleShape V A f D := by
      intro z za zf
      obtain ⟨i,ii,rfl⟩ := g.1 _ zf
      exact ⟨i,ta _ dd _ ii,ii,_,(g.2 _ ii).1,
        (ordered_in_iff ta za (ta _ dd _ ii) (g.2 _ ii).1).mpr rfl⟩
    have dst : tupleShape V B (V.app π f) (V.app π D) :=
      (p.transfer3 (tupleShape.form V) old dd old).mp src
    rw [atD] at dst
    have uniq i (u : V.mem i D) y (yb : V.mem y B) (iy : V.atPair (V.app π f) i y) :
        y = V.app π (V.app f i) := by
      have hit : V.atPair (V.app π f) (V.app π i) y := by rwa [onD _ u]
      exact actual_aligned_unique_at p ta tb old (ta _ dd _ u) (g.2 _ u).1
        (fun _ b => (map_at g b).symm) _ yb hit
    refine ⟨?_,?_⟩
    · intro z q
      have zb := tb _ (p.1.2 _ old).1 _ q
      obtain ⟨i,ib,u,y,yb,r⟩ := dst _ zb q
      have eq := (ordered_in_iff tb zb ib yb).mp r
      subst z
      have app := V.laws.application _ _ _ q (fun z₀ h =>
        (uniq _ u _ (Emb.edge_mem tb (p.1.2 _ old).1 h) h).trans (uniq _ u _ yb q).symm)
      exact ⟨i,u,by rw [app]⟩
    intro i u
    have q := graph _ u
    have app := V.laws.application _ _ _ q (fun z₀ h => uniq _ u _ (Emb.edge_mem tb (p.1.2 _ old).1 h) h)
    rw [app]
    exact ⟨(p.1.2 _ (g.2 _ u).1).1,q⟩
  refine ⟨m,?_⟩
  intro x y
  constructor
  · intro xy
    have u := (pair_domain m xy).1
    have q := (map_at m (graph _ u)).symm.trans (map_at m xy)
    exact ⟨_,(g.2 _ u).2,q ▸ (p.1.2 _ (g.2 _ u).1).2⟩
  rintro ⟨z,xz,zy⟩
  rw [← map_at p.1 zy,← map_at g xz]
  exact graph x (pair_domain g xz).1

end IU13B2.Dyadic.InternalTree.Loom
