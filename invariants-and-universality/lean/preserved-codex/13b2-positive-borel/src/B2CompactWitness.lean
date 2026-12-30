import B2CompactRestore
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
def lightAt (V : ZFCModel.{0}) (B D e o C EL ER ML MR Fl Fr Bdy X δ ν β W N : V.obj) :=
  ∃ U, V.mem U B ∧ ∃ E, V.mem E B ∧ ∃ S, V.mem S B ∧
    twoDown V B U ∧ V.mem ν U ∧ V.mem δ U ∧ V.mem X U ∧ V.mem β U ∧
    lightNotebook V D e o C EL ER ML MR Fl Fr Bdy U E S ∧
    lightDisplay V D e o C U E S X δ ν β W N

theorem lightAt.ticket (V : ZFCModel.{0}) (D e o C EL ER ML MR Fl Fr Bdy X δ ν β W N : Nat) :
    relativeTicket V (fun B s => lightAt V B (s D) (s e) (s o) (s C) (s EL) (s ER)
      (s ML) (s MR) (s Fl) (s Fr) (s Bdy) (s X) (s δ) (s ν) (s β) (s W) (s N)) := by
  unfold lightAt
  iterate 3 apply relativeTicket.some
  apply relativeTicket.both
  · exact twoDown.ticket V 2
  iterate 4
    apply relativeTicket.both
    · apply relativeTicket.mem
  apply relativeTicket.both
  · exact lightNotebook.ticket V (D+3) (e+3) (o+3) (C+3) (EL+3) (ER+3) (ML+3) (MR+3)
      (Fl+3) (Fr+3) (Bdy+3) 2 1 0
  exact lightDisplay.ticket V (D+3) (e+3) (o+3) (C+3) 2 1 0 (X+3) (δ+3) (ν+3) (β+3) (W+3) (N+3)

abbrev lightIn (G : SharpEMDecoder V) (B D X δ ν β W N : V.obj) :=
  lightAt V B D V.empty V.omega G.C G.EL G.ER G.ML G.MR G.Fl G.Fr G.Bdy X δ ν β W N

theorem lightIn.decode
    (p : playBase G δ (V.ordered X f) τ W A) (l : Inaccessible V δ)
    (s : levels V δ L) (n : V.mem ν δ) (q₀ : V.mem τ β) (o₀ : V.Ordinal β)
    (v : levels V (plusThree V β) H)
    (w : ∀ z, V.mem z J ↔ V.Map z V.omega (V.app L ν))
    (cells : ∀ c z, V.atPair N c z → V.mem c G.C ∧ V.Map z V.omega (V.app L ν))
    (t : lightIn G (V.app H (plusThree V β)) D (V.ordered X f) δ ν β J N) :
    rankFragment V V.omega V.empty δ L G.C (V.app W τ) A X f ν N β (V.succ β) := by
  obtain ⟨U,_,E,_,T,_,h,x₁,x₂,x₃,x₄,g,r⟩ := t
  obtain ⟨y,z⟩ := threeColumnPower v o₀
  rw [y] at h
  have eq := (h.unique (twoDown.power V _)).trans z.symm
  have ob := plusThree.ordinal o₀
  have vd := o₀.1 _ q₀ _ p.large
  have small : V.mem δ (V.succ (plusThree V β)) := below_top (below_top (below_top (below_top vd)))
  have d : V.sub (V.app L ν) U := by
    rw [eq,← v.agree s ob small (below_top n)]
    exact v.mono ob (below_top (below_top (at_top _ _))) (below_top (o₀.1 _ vd _ n))
  obtain ⟨H₁,v₁⟩ := v.restrict ob (below_top (at_top _ _))
  obtain ⟨_,_,_,_,_,_,fr,j₁⟩ := sharp_actual_em_literal_frame_rows G U V.empty
  exact replyReads.atHeight p l s n q₀ (ordinal_succ_native o₀) (at_top _ _) v₁
    (eq.trans (v.agree v₁ ob (below_top (below_top (at_top _ _))) (at_top _ _))) fr
      (r.read g d w j₁.step x₁ x₂ x₃ x₄) cells

end IU13B2.Dyadic.InternalTree.Loom
