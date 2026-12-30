import B2IssuerFactorTest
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

/-- A cut in the actual target of the preceding short arrow. It is
    formed without seeing any proposed next issuer. -/
def displaced (V : ZFCModel.{0}) (T c U : V.obj) :=
  ∀ x, V.mem x U ↔ V.mem x T ∧ ∃ y, V.atPair c x y ∧ V.mem x y

theorem issuedEdge.displacedPoint (a : issuedEdge V A T f)
    (ta : V.isTrans A) (tt : V.isTrans T) (fm : V.Map f A T)
    (cl : seedClosed V a.κ A) :
    ∃ c D, Elementary V T (V.app a.j A) c ∧ displaced V T c D ∧
      (∀ x, V.mem x a.ℓ → V.mem x T ∧ V.app c x = x) ∧
      (∀ x, V.mem x A → V.app c (V.app f x) = V.app a.j x) ∧
      ∀ X q (b : issuedEdge V T X q), V.isTrans X → V.Map q T X → V.sub a.ℓ b.κ →
        V.mem b.κ T → (meetsNext a b ↔ V.app b.j T = V.app a.j A ∧ V.sub c b.j) ∧
          (meetsNext a b → V.mem b.κ D ∧ ∀ x, V.mem x b.κ → ¬ V.mem x D) := by
  obtain ⟨c,el,fixed,sq,test⟩ := a.factorTest ta tt fm cl
  obtain ⟨D,cut⟩ := V.cut T (V.env c)
    (fun s => ∃ y, V.atPair (s 1) (s 0) y ∧ V.mem (s 0) y) (by sets16410)
  change displaced V T c D at cut
  refine ⟨c,D,el,cut,fixed,sq,?_⟩
  intro X q b tx qm sub k
  have u := test _ _ b tx qm sub
  refine ⟨u,?_⟩
  intro h
  have s := (u.mp h).2
  refine ⟨(cut _).mpr ⟨k,_,(el.1.2 _ k).2,?_⟩,?_⟩
  · rw [← map_at b.issuer.el.1 (s _ (el.1.2 _ k).2)]
    exact b.moves
  intro x lo d
  obtain ⟨_,y,t,p⟩ := (cut _).mp d
  rw [← map_at b.issuer.el.1 (s _ t),b.issuer.fixed _ lo] at p
  exact not_self p


end IU13B2.Dyadic.InternalTree.Loom
