import B2OwnIndexSubtree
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


variable {φ : Formula} {h₀ : Nat} {ψ : Formula}

theorem markQuery.mark (p : markQuery G φ e k) (q : SharpEMReads G U B E D I T R W)
    (m : V.Map f V.omega U) :
    V.atPair T (sharpProgramCode V e k 2) f ↔ V.mem (V.app f V.empty) B := by
  obtain ⟨_,_,el,_,ml,_,mk,fl,_,bd⟩ := G.literal
  have atom (i : Nat) (A) (a : V.Rel G.C V.omega A (sharpRootRead V (sharpTag V i)))
      (j) (b : V.atPair A (sharpProgramCode V e k 2) j) : i = 4 ∧ j = V.empty := by
    have x := (p.leaf _ _).mp ((sharp_literal_root_read V _ _ _ _ _).mp
      ((a.2 _ _ (p.code _) (sharp_rel_bound_cross a b).2).mp b))
    exact ⟨sharp_tag_injective V x.1,x.2⟩
  have kid (i : Nat) (A) (a : V.Rel G.C G.C A (sharpChildRead V (sharpTag V i)))
      (j) (b : V.atPair A (sharpProgramCode V e k 2) j) : i = 4 := by
    obtain ⟨_,_,t⟩ := (sharp_literal_child_read V _ _ _ _ _).mp
      ((a.2 _ _ (p.code _) (sharp_rel_bound_cross a b).2).mp b)
    exact sharp_tag_injective V ((p.leaf _ _).mp t).1
  rw [q.step _ _ (p.code _) m]
  constructor
  · rintro ((⟨_,_,_,x,_⟩|⟨_,_,_,_,x,_⟩|⟨i,y,a,b,r⟩)|⟨_,_,_,_,x,_⟩|⟨⟨_,_,x⟩,_⟩)
    · exact absurd (atom _ _ el _ x).1 (by decide)
    · exact absurd (atom _ _ ml _ x).1 (by decide)
    · obtain ⟨_,rfl⟩ := atom _ _ mk _ a
      rwa [map_at m b]
    · exact absurd (kid _ _ fl _ x) (by decide)
    exact absurd (kid _ _ bd _ x) (by decide)
  intro b
  exact .inl (.inr (.inr ⟨V.empty,_,(mk.2 _ _ (p.code _) V.laws.infinity.1.1).mpr
    ((sharp_literal_root_read V _ _ _ _ _).mpr ((p.leaf _ _).mpr ⟨rfl,rfl⟩)),
      (m.2 _ V.laws.infinity.1.1).2,b⟩))

end IU13B2.Dyadic.InternalTree.Loom
