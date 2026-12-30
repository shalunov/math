import B2MarkedBankMove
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


def windowOn (V : ZFCModel.{0}) (Q A B : V.obj) :=
  ∀ x, V.mem x B ↔ V.mem x A ∧ V.mem x Q

theorem windowOn.make (v : levels V ρ H)
    (a : V.mem A (V.app H ρ)) (Q : V.obj) :
    ∃ B, V.mem B (V.app H ρ) ∧ windowOn V Q A B := by
  obtain ⟨B,p⟩ := V.cut A (V.env Q) (fun s => V.mem (s 0) (s 1)) (by sets16410)
  exact ⟨_,rank_subset_mem v a (fun _ w => ((p _).mp w).1),p⟩

theorem windowOn.image (h : windowOn V Q A B)
    (e : Elementary V X Y j) (s : V.isTrans X) (t : V.isTrans Y)
    (q : V.mem Q X) (a : V.mem A X) (b : V.mem B X) :
    windowOn V (V.app j Q) (V.app j A) (V.app j B) := by
  have g : relativeTicket V (fun D u => ∀ x, V.mem x D →
      (V.mem x (u 2) ↔ V.mem x (u 1) ∧ V.mem x (u 0))) := by
    apply relativeTicket.each
    exact (relativeTicket.mem V 0 3).iff ((relativeTicket.mem V 0 2).both (relativeTicket.mem V 0 1))
  have l := (innerEmbedding.ofFull e s t).read g (push Q (push A (V.env B)))
    (by rintro (_|_|_); exact q; exact a; exact b)
  have m := l.mp (fun i _ => h i)
  intro x
  exact ⟨fun p => (m x (t _ (e.1.2 _ b).1 _ p)).mp p,
    fun p => (m x (t _ (e.1.2 _ a).1 _ p.1)).mpr p⟩

theorem localMove.window
    (r : localMove V δ W Z κ ℓ θ R Y j A)
    (v : levels V ρ H) (h : Inaccessible V ρ) (e : A = V.app H ρ)
    (k : V.mem κ ρ) (z : Inaccessible V ℓ)
    (p : windowOn V U (V.app W σ) B) (a : V.mem (V.app W σ) A) (b : V.mem B A)
    (bound : V.sub Z (V.app W δ)) (small : V.sub U (V.app W δ))
    (u : V.mem i κ) (tag : ∀ y, V.atPair Z i y ↔ V.mem y U)
    (ks : V.mem κ σ) (sd : V.mem σ δ)
    (t : V.mem x (V.app W ℓ)) (m : V.mem x U) : V.mem x (V.app r.f B) := by
  obtain ⟨π,d⟩ := r.raw
  obtain ⟨xt,fix⟩ := r.inaccessibleSupport v h e k z d _ t
  have w := r.issuer
  have ax := issuer_below w _ w.ax
  have tr := w.r.trans w.θo (at_top _ _)
  have h₁ := p.image w.el tr w.ty (issuer_under_top w small) (tr _ ax _ a) (tr _ ax _ b)
  have hit := (h₁ _).mpr ⟨r.hitRank ks sd _ t,(issuer_tagged w bound small u tag t).mp m⟩
  have e₁ := d.el.mem_iff xt (r.step.1.2 _ b).1
  rwa [fix,d.square _ b,iff_true_intro hit,true_iff] at e₁

end IU13B2.Dyadic.InternalTree.Loom
