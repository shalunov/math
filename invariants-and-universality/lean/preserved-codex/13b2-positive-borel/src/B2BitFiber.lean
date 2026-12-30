import B2MovingHull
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

def bitFiber (V : ZFCModel.{0}) (X P f C : V.obj) :=
  ∀ i, V.mem i X → ∀ x, V.mem x X → graphIn V X P i x →
    (graphIn V X C i x ↔ ∃ z, V.mem z X ∧ graphIn V X f i z ∧ graphIn V X z x x)

theorem bitFiber.form (V : ZFCModel.{0}) :
    Adm V (fun X u => bitFiber V X (u 0) (u 1) (u 2)) := by
  have g := graphIn_adm V 2 3 4 (by decide) (by decide) (by decide)
  have p := graphIn_adm V 0 3 4 (by decide) (by decide) (by decide)
  have f := graphIn_adm V 1 3 5 (by decide) (by decide) (by decide)
  have a := graphIn_adm V 5 4 4 (by decide) (by decide) (by decide)
  refine (((p.imp (g.iff ((f.and a).some 5))).all 4).all 3).congr ?_
  intro X s
  simp (disch := decide) only [bitFiber,Function.update_self,Function.update_of_ne]

theorem bitFiber.make (tx : V.isTrans X) (px : V.mem P X) (fx : V.mem f X)
    (power : V.mem (V.power P) X) :
    ∃ C, V.mem C (V.power P) ∧ bitFiber V X P f C := by
  obtain ⟨C,h⟩ := V.cut P (V.env f) (fun u =>
    ∃ i x z, u 0 = V.ordered i x ∧ V.atPair (u 1) i z ∧ V.atPair z x x) (by sets16410)
  change ∀ a, V.mem a C ↔ V.mem a P ∧ ∃ i x z, a = V.ordered i x ∧
    V.atPair f i z ∧ V.atPair z x x at h
  have low := (V.laws.power_spec _ _).mpr (show V.sub C P from fun _ c => ((h _).mp c).1)
  refine ⟨C,low,?_⟩
  intro i u x v g
  rw [graphIn_iff tx (tx _ power _ low) u v]
  constructor
  · intro q
    obtain ⟨_,i',x',z,e,t,m⟩ := (h _).mp q
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    have zm := Emb.edge_mem tx fx t
    exact ⟨z,zm,(graphIn_iff tx fx u zm).mpr t,(graphIn_iff tx zm v v).mpr m⟩
  rintro ⟨z,zm,t,m⟩
  exact (h _).mpr ⟨(graphIn_iff tx px u v).mp g,i,x,z,rfl,
    (graphIn_iff tx fx u zm).mp t,(graphIn_iff tx zm v v).mp m⟩

theorem bitFiber.code (e : Elementary V X Y j) (tx : V.isTrans X)
    (ty : V.isTrans Y) (a : V.mem A X) (p : V.mem P X)
    (pp : V.mem (V.power P) X) (r : V.Product A A P) (g : V.mem f X)
    (u : V.mem i (V.app j A)) (at₀ : V.atPair (V.app j f) i y)
    (only : ∀ z, V.atPair (V.app j f) i z → z = y) :
    ∃ C, V.mem C (V.power P) ∧
      ∀ x, V.mem x (V.app j A) → (V.atPair y x x ↔ V.atPair (V.app j C) i x) := by
  obtain ⟨C,m,c⟩ := bitFiber.make tx p g pp
  have cx := tx _ pp _ m
  have m₁ : bitFiber V Y (V.app j P) (V.app j f) (V.app j C) :=
    (e.transfer3 (bitFiber.form V) p g cx).mp c
  have iY := ty _ (e.1.2 _ a).1 _ u
  have z := (e.1.2 _ g).1
  have yY := Emb.edge_mem ty z at₀
  refine ⟨C,m,?_⟩
  intro x v
  have xY := ty _ (e.1.2 _ a).1 _ v
  have h := fullRectangle.image e tx ty a a p r u v
  rw [← graphIn_iff ty (e.1.2 _ cx).1 iY xY,
    m₁ _ iY _ xY ((graphIn_iff ty (e.1.2 _ p).1 iY xY).mpr h)]
  constructor
  · exact fun d => ⟨_,yY,(graphIn_iff ty z iY yY).mpr at₀,(graphIn_iff ty yY xY xY).mpr d⟩
  rintro ⟨t,yt,k,d⟩
  exact only _ ((graphIn_iff ty z iY yt).mp k) ▸ (graphIn_iff ty yt xY xY).mp d


end IU13B2.Dyadic.InternalTree.Loom
