import B2CompactAtom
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


variable {C EL ER ML MR Fl Fr Bdy o : V.obj}
def lightClause (V : ZFCModel.{0}) (D e o C EL ER ML MR Fl Fr Bdy U E S c p : V.obj) :=
  lightAtom V D e o U EL ER ML MR c p ∨
  (∃ d, V.mem d C ∧ ∃ r, V.mem r C ∧ V.atPair Fl c d ∧ V.atPair Fr c r ∧
    (lightTrue V D e o U S d p → lightTrue V D e o U S r p)) ∨
  (∃ d, V.mem d C ∧ V.atPair Bdy c d) ∧
    ∀ d, V.mem d C → V.atPair Bdy c d → ∀ x, V.mem x U →
      ∃ q, V.mem q E ∧ lightShift V D e o U p q x ∧ lightTrue V D e o U S d q

theorem lightClause.ticket (V : ZFCModel.{0}) (D e o C EL ER ML MR Fl Fr Bdy U E S c p : Nat) :
    relativeTicket V (fun _ s => lightClause V (s D) (s e) (s o) (s C) (s EL) (s ER)
      (s ML) (s MR) (s Fl) (s Fr) (s Bdy) (s U) (s E) (s S) (s c) (s p)) := by
  unfold lightClause
  repeat' first | apply lightAtom.ticket | apply lightTrue.ticket | apply lightShift.ticket |
    apply relativeTicket.either | apply relativeTicket.both | apply relativeTicket.inside |
    apply relativeTicket.hit | apply relativeTicket.atPair | apply relativeTicket.imp

theorem lightRow.clause (r : lightRow V D V.empty V.omega U p f)
    (m : V.Map f V.omega U) (z : V.mem p E) (w : lightClosed V D V.empty V.omega U E)
    (same : ∀ i, V.mem i G.C →
      (V.atPair G.Fl c i ∨ V.atPair G.Fr c i ∨ V.atPair G.Bdy c i) →
      ∀ q, V.mem q E → ∀ b, V.Map b V.omega U → lightRow V D V.empty V.omega U q b →
      (lightTrue V D V.empty V.omega U T i q ↔ V.atPair R i b)) :
    lightClause V D V.empty V.omega G.C G.EL G.ER G.ML G.MR G.Fl G.Fr G.Bdy U E T c p ↔
    sharpEMClause G U V.empty R c f := by
  unfold lightClause sharpEMClause
  refine or_congr (r.atom m) (or_congr ?_ (and_congr_right fun _ => ?_))
  · constructor
    · rintro ⟨d,k,y,l,h,t,b⟩
      exact ⟨d,y,k,l,h,t,fun u => (same _ l (.inr (.inl t)) _ z _ m r).mp
        (b ((same _ k (.inl h) _ z _ m r).mpr u))⟩
    rintro ⟨d,y,k,l,h,t,b⟩
    exact ⟨d,k,y,l,h,t,fun u => (same _ l (.inr (.inl t)) _ z _ m r).mpr
      (b ((same _ k (.inl h) _ z _ m r).mp u))⟩
  constructor
  · intro a d x dc bd xu
    obtain ⟨q,v,k,t⟩ := a d dc bd x xu
    obtain ⟨b,bm,sh⟩ := sharp_assignment_push_exists xu m
    exact ⟨b,bm,sh,(same _ dc (.inr (.inr bd)) _ v _ bm ((r.prepend m bm sh).mp k)).mp t⟩
  intro a d dc bd x xu
  obtain ⟨b,bm,sh,t⟩ := a _ _ dc bd xu
  obtain ⟨q,v,k⟩ := w p z x xu
  exact ⟨q,v,k,(same _ dc (.inr (.inr bd)) _ v _ bm ((r.prepend m bm sh).mp k)).mpr t⟩

end IU13B2.Dyadic.InternalTree.Loom
