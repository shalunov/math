import B2TargetRelation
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

theorem graphFiber.make (tx : V.isTrans X) (px : V.mem P X) (fx : V.mem f X)
    (power : V.mem (V.power P) X) :
    ∃ C, V.mem C (V.power P) ∧ graphFiber V X P f C := by
  obtain ⟨C,h⟩ := V.cut P (V.env f) (fun u =>
    ∃ i x z, u 0 = V.ordered i x ∧ V.atPair (u 1) i z ∧ V.mem x z) (by sets16410)
  change ∀ a, V.mem a C ↔ V.mem a P ∧ ∃ i x z, a = V.ordered i x ∧
    V.atPair f i z ∧ V.mem x z at h
  have low := (V.laws.power_spec _ _).mpr (show V.sub C P from fun _ c => ((h _).mp c).1)
  refine ⟨C,low,?_⟩
  intro i u x v g
  rw [graphIn_iff tx (tx _ power _ low) u v]
  constructor
  · intro q
    obtain ⟨_,i',x',z,e,t,m⟩ := (h _).mp q
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    have zm := Emb.edge_mem tx fx t
    exact ⟨z,zm,(graphIn_iff tx fx u zm).mpr t,m⟩
  rintro ⟨z,zm,t,m⟩
  exact (h _).mpr ⟨(graphIn_iff tx px u v).mp g,i,x,z,rfl,(graphIn_iff tx fx u zm).mp t,m⟩

theorem graphFiber.code (e : Elementary V X Y j) (tx : V.isTrans X)
    (ty : V.isTrans Y) (a : V.mem A X) (b : V.mem B X) (p : V.mem P X)
    (pp : V.mem (V.power P) X) (r : V.Product A B P) (g : V.mem f X)
    (u : V.mem i (V.app j A)) (at₀ : V.atPair (V.app j f) i y)
    (only : ∀ z, V.atPair (V.app j f) i z → z = y) :
    ∃ C, V.mem C (V.power P) ∧
      ∀ x, V.mem x (V.app j B) → (V.mem x y ↔ V.atPair (V.app j C) i x) := by
  obtain ⟨C,m,c⟩ := graphFiber.make tx p g pp
  have cx := tx _ pp _ m
  have m₁ : graphFiber V Y (V.app j P) (V.app j f) (V.app j C) :=
    (e.transfer3 (graphFiber.form V) p g cx).mp c
  have iY := ty _ (e.1.2 _ a).1 _ u
  have z := (e.1.2 _ g).1
  have yY := Emb.edge_mem ty z at₀
  refine ⟨C,m,?_⟩
  intro x v
  have xY := ty _ (e.1.2 _ b).1 _ v
  have h := fullRectangle.image e tx ty a b p r u v
  rw [← graphIn_iff ty (e.1.2 _ cx).1 iY xY,
    m₁ _ iY _ xY ((graphIn_iff ty (e.1.2 _ p).1 iY xY).mpr h)]
  constructor
  · exact fun d => ⟨_,yY,(graphIn_iff ty z iY yY).mpr at₀,d⟩
  rintro ⟨t,yt,k,d⟩
  exact only _ ((graphIn_iff ty z iY yt).mp k) ▸ d


end IU13B2.Dyadic.InternalTree.Loom
