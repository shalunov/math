import B2ExtendTestVary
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


theorem tailAgrees.splice (s : V.Map x n X) (t : V.Map y m X) (o : V.sub n m) :
    ∃ z, V.Map z m X ∧ tailAgrees V m n y z ∧ V.sub x z := by
  obtain ⟨R,r⟩ := V.relate m X (push n (push x (V.env y)))
    (fun s => (V.mem (s 0) (s 2) ∧ V.atPair (s 3) (s 0) (s 1)) ∨
      (¬V.mem (s 0) (s 2) ∧ V.atPair (s 4) (s 0) (s 1))) (by int16410)
  change V.Rel m X R (fun i b => (V.mem i n ∧ V.atPair x i b) ∨
    (¬V.mem i n ∧ V.atPair y i b)) at r
  obtain ⟨z,u,p⟩ := select r (fun i a => by
    by_cases w : V.mem i n
    · exact ⟨_,(s.2 _ w).1,.inl ⟨w,(s.2 _ w).2⟩⟩
    exact ⟨_,(t.2 _ a).1,.inr ⟨w,(t.2 _ a).2⟩⟩)
  exact ⟨z,u,(tailAgrees.iff t u).mpr fun _ a b => map_at t ((p _ a).resolve_left
    (fun v => b v.1)).2,frontBlock.sub s u o fun _ a => map_at s
      ((p _ (o _ a)).resolve_right fun v => v.1 a).2⟩

def extendsOne (V : ZFCModel.{0}) (D r : V.obj) := ∃ x, V.mem x D ∧ V.sub x r

theorem frontBlock.release (b : frontBlock V U P D F) (o : V.sub n m)
    (s : codes V n X U) (t : codes V m X P) (l : V.mem a m) (z : ¬V.mem a n)
    (q : ∀ y, V.mem y P → (V.mem y B ↔ V.mem y F ∧ lookupBlock V a n y))
    (v : V.mem y P) : released V m n P B y ↔ extendsOne V D (V.app y a) := by
  have p := (t _).mp v
  constructor
  · rintro ⟨u,e,h,j⟩
    obtain ⟨f,w⟩ := (q _ e).mp h
    have u' := (t _).mp e
    obtain ⟨x,g,d⟩ := chartRestrict u' o (fun _ w => w)
    have sub := frontBlock.sub g u' o d
    rw [(tailAgrees.iff p u').mp j _ l z]
    exact ⟨_,(b.2.2 _ _ ((s _).mpr g) e sub).mpr f,(lookupBlock.iff g u' sub l).mp w⟩
  rintro ⟨x,e,u⟩
  have e' := b.1 _ e
  have g := (s _).mp e'
  obtain ⟨r,w,h,sub⟩ := tailAgrees.splice g p o
  have d := (t _).mpr w
  rw [(tailAgrees.iff p w).mp h _ l z] at u
  exact ⟨_,d,(q _ d).mpr ⟨(b.2.2 _ _ e' d sub).mp e,(lookupBlock.iff g w sub l).mpr u⟩,h⟩

end IU13B2.Dyadic.InternalTree.Loom
