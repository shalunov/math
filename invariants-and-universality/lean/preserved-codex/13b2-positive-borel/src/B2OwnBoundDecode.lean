import B2OwnPathProjection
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

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}



/-- A relation on a fixed set, with possible repetitions among the names. -/
def boardCoding (V : ZFCModel.{0}) (D R X f : V.obj) :=
  V.isTrans X ∧ V.Map f D X ∧
  (∀ x, V.mem x X → ∃ i, V.mem i D ∧ V.atPair f i x) ∧
  ∀ i, V.mem i D → ∀ j, V.mem j D → ∀ x y, V.atPair f i x → V.atPair f j y →
    (V.atPair R i j ↔ V.mem x y)

theorem boardCoding.code (V : ZFCModel.{0}) (d r x f : Nat) :
    V.D (fun s => boardCoding V (s d) (s r) (s x) (s f)) := by
  unfold boardCoding IU16410.Sets.isTrans
  sets16410

theorem boardCoding.edge (r : boardCoding V D R X f) (a : V.mem i D) (b : V.mem j D) :
    V.atPair R i j ↔ V.mem (V.app f i) (V.app f j) :=
  r.2.2.2 i a j b _ _ (r.2.1.2 _ a).2 (r.2.1.2 _ b).2

theorem boardCoding.unique (a : boardCoding V D R X f) (b : boardCoding V D R Y F) : X = Y := by
  obtain ⟨Z,k⟩ := V.cut X (push D (push f (V.env F))) (fun s =>
    ∃ i y, V.mem i (s 1) ∧ V.atPair (s 2) i (s 0) ∧ V.atPair (s 3) i y ∧ s 0 ≠ y)
    (by sets16410)
  change ∀ z, V.mem z Z ↔ V.mem z X ∧
    ∃ i y, V.mem i D ∧ V.atPair f i z ∧ V.atPair F i y ∧ z ≠ y at k
  have bad (i) (w : V.mem i D) (e : V.app f i ≠ V.app F i) : V.mem (V.app f i) Z :=
    (k _).mpr ⟨(a.2.1.2 _ w).1,_,_,w,(a.2.1.2 _ w).2,(b.2.1.2 _ w).2,e⟩
  have eq (i) (w : V.mem i D) : V.app f i = V.app F i := by
    by_contra no
    obtain ⟨z,v,q⟩ := V.laws.foundation _ (nonempty_set (bad i w no))
    obtain ⟨_,j,y,u,l,p,t⟩ := (k _).mp v
    rw [← map_at a.2.1 l,← map_at b.2.1 p] at t
    rw [←map_at a.2.1 l] at q
    have earlier (m) (h : V.mem m D) (d : V.atPair R m j) : V.app f m = V.app F m :=
      Classical.byContradiction fun r => q _ ((a.edge h u).mp d) (bad _ h r)
    apply t
    apply V.laws.ext
    intro x
    constructor
    · intro s
      obtain ⟨m,h,g⟩ := a.2.2.1 _ (a.1 _ (a.2.1.2 _ u).1 _ s)
      rw [←map_at a.2.1 g] at s ⊢
      have d := (a.edge h u).mpr s
      rw [earlier _ h d]
      exact (b.edge h u).mp d
    intro s
    obtain ⟨m,h,g⟩ := b.2.2.1 _ (b.1 _ (b.2.1.2 _ u).1 _ s)
    rw [←map_at b.2.1 g] at s ⊢
    have d := (b.edge h u).mpr s
    rw [←earlier _ h d]
    exact (a.edge h u).mp d
  apply V.laws.ext
  intro x
  constructor
  · intro l
    obtain ⟨i,w,s⟩ := a.2.2.1 _ l
    rw [←map_at a.2.1 s,eq i w]
    exact (b.2.1.2 _ w).1
  intro l
  obtain ⟨i,w,s⟩ := b.2.2.1 _ l
  rw [←map_at b.2.1 s,←eq i w]
  exact (a.2.1.2 _ w).1

end IU13B2.Dyadic.InternalTree.Loom
