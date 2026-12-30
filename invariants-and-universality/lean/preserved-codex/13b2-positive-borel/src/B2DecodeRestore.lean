import B2DecodeCode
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



theorem stageDecoding.restore (d : stageDecoding V a E A B f)
    (q : ordinalCode V a E Y p) (t : V.isTrans Y) :
    A = a ∧ B = Y ∧ f = p := by
  obtain ⟨D,r⟩ := V.cut Y (push a (push p (V.env f)))
    (fun s => ∃ i, V.mem i (s 1) ∧ V.atPair (s 2) i (s 0) ∧ ¬ V.atPair (s 3) i (s 0))
    (by sets16410)
  change ∀ z, V.mem z D ↔ V.mem z Y ∧ ∃ i, V.mem i a ∧ V.atPair p i z ∧ ¬ V.atPair f i z at r
  have x : ∀ i, V.mem i a → V.atPair f i (V.app p i) := by
    intro i x
    by_contra bad
    have h := q.1.2 _ x
    obtain ⟨z,u,b⟩ := V.laws.foundation D (nonempty_set ((r _).mpr ⟨h.1,i,x,h.2,bad⟩))
    obtain ⟨_,k,k₁,l,y⟩ := (r _).mp u
    rw [← map_at q.1 l] at b y
    apply y
    apply d.restoreAt q t k₁
    intro j j₁ j₂
    by_contra no
    exact b _ j₂ ((r _).mpr ⟨(q.1.2 _ j₁).1,_,j₁,(q.1.2 _ j₁).2,no⟩)
  have e : f = p := by
    apply V.laws.ext
    intro z
    constructor
    · intro w
      obtain ⟨i,v,rfl⟩ := d.2.1.1 _ w
      rw [map_at d.2.1 (x _ (d.1 _ v))]
      exact (q.1.2 _ (d.1 _ v)).2
    intro w
    obtain ⟨i,v,rfl⟩ := q.1.1 _ w
    exact x _ v
  refine ⟨V.laws.ext _ _ (fun i => ⟨d.1 i,fun v => (pair_domain d.2.1 (x _ v)).1⟩),?_,e⟩
  apply V.laws.ext
  intro z
  constructor
  · intro w
    obtain ⟨i,_,v⟩ := d.2.2.2.1 _ w
    rw [e] at v
    exact (pair_domain q.1 v).2
  intro w
  obtain ⟨i,v,rfl⟩ := q.2.1 _ w
  exact (pair_domain d.2.1 (x _ v)).2

theorem stageDecoder.fromCode (s' : stageDecoder V X) (o : V.Ordinal a) (m : V.mem a X)
    (h : ordinalCode V a E Y p) (t : V.isTrans Y) (e : V.mem E X) :
    V.mem Y X ∧ V.mem p X := by
  obtain ⟨A,_,B,b,f,u,d⟩ := s' _ m o _ e
  obtain ⟨_,rfl,rfl⟩ := d.restore h t
  exact ⟨b,u⟩

end IU13B2.Dyadic.InternalTree.Loom
