import B2SectionLocalTrim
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


theorem widthGuard.definable (V : ZFCModel.{0}) (x w l : Nat) :
    V.D (fun s => widthGuard V (s x) (s w) (s l)) := by
  refine ZFCModel.D.congr (P := fun s => V.mem (s w) (s l) ∧ ∀ a, V.mem a (s l) →
    (∀ f, V.mem f (s x) → LevyGraph V f a (s l) → ¬widthUp V f a (s l)) ∧
    ∀ P, V.mem P (s x) → (∀ z, V.mem z P → V.sub z a) →
      ∀ p, V.mem p (s x) → LevyGraph V p (s l) P → ¬widthCode V P (s l) p) ?_ ?_
  · unfold LevyGraph widthUp widthCode
    int16410
  intro s
  constructor
  · exact fun ⟨u,v⟩ => ⟨u,fun a b =>
      ⟨fun _ m i => (v _ b).1 _ m (LevyGraph.of_map i),
        fun _ m i _ z p => (v _ b).2 _ m i _ z (LevyGraph.of_map p)⟩⟩
  exact fun ⟨u,v⟩ => ⟨u,fun a b =>
    ⟨fun _ m i => (v _ b).1 _ m i.map,fun _ m i _ z p => (v _ b).2 _ m i _ z p.map⟩⟩

theorem widthGuard.least (h : Inaccessible V κ) (v : levels V κ H)
    (b : Inaccessible V β) (m : V.mem β κ) :
    ∃ ν, V.mem ν κ ∧ V.sub ν β ∧ Inaccessible V ν ∧ ∀ τ', V.mem τ' ν → ¬ Inaccessible V τ' := by
  obtain ⟨P,p⟩ := V.cut (V.succ β) (push (V.app H κ) (V.env V.omega))
    (fun s => widthGuard V (s 1) (s 2) (s 0)) (by apply widthGuard.definable)
  change ∀ z, V.mem z P ↔ V.mem z (V.succ β) ∧ widthGuard V (V.app H κ) V.omega z at p
  obtain ⟨ν,t,r⟩ := V.laws.foundation _ (nonempty_set ((p _).mpr ⟨at_top _ _,widthGuard.down b _⟩))
  obtain ⟨q,a⟩ := (p _).mp t
  have s : V.sub ν β ∧ V.mem ν κ := by
    rcases (V.mem_succ _ _).mp q with z|rfl
    · exact ⟨b.1.1.1 _ z,h.1.1.1 _ m _ z⟩
    exact ⟨fun _ n => n,m⟩
  have u := v.ordinals h.1.1 (at_top _ _) _ s.2
  exact ⟨_,s.2,s.1,widthGuard.up h v (ord_mem h.1.1 s.2) u a,fun _ z k =>
    r _ z ((p _).mpr ⟨below_top (s.1 _ z),widthGuard.down k _⟩)⟩

end IU13B2.Dyadic.InternalTree.Loom
