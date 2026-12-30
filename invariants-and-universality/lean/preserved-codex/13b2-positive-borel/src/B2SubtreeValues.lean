import B2SubtreeQuotient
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


theorem subtreeQuotient.carry (u : subtreeQuotient V A T f I K E F W q)
    (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (d : V.mem A X) (t : V.mem T X) (z : V.mem f X)
    (i : V.mem I A) (k : V.mem K A) (l : V.mem E A) (r : V.mem F A)
    (w : V.mem W X) (m : V.mem q X) :
    subtreeQuotient V (V.app j A) (V.app j T) (V.app j f) (V.app j I) (V.app j K)
      (V.app j E) (V.app j F) (V.app j W) (V.app j q) := by
  have h := innerEmbedding.ofFull e a b
  have ax := a _ d
  have v := elementary_literal_map_image e a b w t m u.map
  refine ⟨u.classes.move h d (ax _ i) (ax _ k) (ax _ l) w,v,?_,?_,?_⟩
  · have test : relativeTicket V (fun _ s => ∀ y, V.mem y (s 0) →
        ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x y) := by
      apply relativeTicket.inside
      apply relativeTicket.hit
      apply relativeTicket.atPair
    have onto : ∀ y, V.mem y (V.app j T) →
        ∃ x, V.mem x (V.app j W) ∧ V.atPair (V.app j q) x y :=
      (h.read test (push T (push W (V.env q)))
        (by rintro (_|_|n); exact t; exact w; exact m)).mp (by
        intro y h'
        obtain ⟨x,b,rfl⟩ := u.onto _ h'
        exact ⟨_,b,(u.map.2 _ b).2⟩)
    intro y s
    obtain ⟨x,l',r'⟩ := onto _ s
    exact ⟨_,l',map_at v r'⟩
  · have test : relativeTicket V (fun _ s => subtreeMembership V (s 0) (s 1)) := by
      unfold subtreeMembership
      apply relativeTicket.eachEdge
      apply relativeTicket.eachEdge
      exact (shortReadTicket _ _ _ _).iff (relativeTicket.mem _ _ _)
    exact (h.read test (push F (V.env q)) (by rintro (_|n); exact ax _ r; exact m)).mp u.read
  have test : relativeTicket V (fun _ s => subtreeDiagonal V (s 0) (s 1) (s 2) (s 3) (s 4)) := by
    unfold subtreeDiagonal
    repeat' first | apply relativeTicket.map | apply relativeTicket.atPair |
      apply relativeTicket.both | apply relativeTicket.eachEdge |
      apply relativeTicket.hit | apply relativeTicket.inside
    have rev : ∀ i k l n, relativeTicket V (fun _ s =>
        ∃ w, V.atPair (s i) w (s k) ∧ w = V.ordered (s l) (s n)) := by
      intro i k l n
      refine (relativeTicket.anyEdge i (C:=fun _ s w y => y = s k ∧
        w = V.ordered (s l) (s n)) ((relativeTicket.eq _ _ _).both (relativeTicket.pair _ _ _ _))).congr ?_
      intro M s
      exact ⟨fun ⟨w,y,r,t,b⟩ => ⟨_,t ▸ r,b⟩,fun ⟨w,r,b⟩ => ⟨_,_,r,rfl,b⟩⟩
    apply rev
  exact (h.read test (push A (push K (push I (push q (V.env f)))))
    (by rintro (_|_|_|_|n); exact d; exact ax _ k; exact ax _ i; exact m; exact z)).mp u.diagonal

end IU13B2.Dyadic.InternalTree.Loom
