import MartinLR.OuterRank
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR
open Classical Computes RR.Internal.Chart RR.Internal.Consumer
open FirstJump.Internal.Shifted (Regular present presentVarD Decided decidedD regular_decides
  Refines stable_decisions join_window)
universe u
variable {M : Model.{u}} {b B m r s t v x y : Real M} {d e g i j n q w : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z U : Γ → Real M} {I J K : Γ → N M}
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal.Listing.Lottery.Shift
open FirstJump.Minima.Internal (evenPart oddPart even_join odd_join)
variable {F : Real M → M.obj} {f P Z₀ : Real M} {β Δ : Real M → Real M} 
open FirstJump.Majorants.Internal (pairPart seedPart pairD seedD pair_join seed_join
  pair_agree seed_agree split_join)

open RR.Internal.Reading FirstJump.Internal.Shifted

open FirstJump.Minima.Internal (EffectivelyClosed)
variable {L : Real M → Real M → Prop} {o : Recovery.AddressOrder M} {u : Real M → Real M}

variable {α : Real M → Real M}


theorem nested_positive {A H : Real M → Prop} (p : RR.Internal.Positive A)
    (b : N M) (u : AE (fun r => A r → ¬ Thin (fun s => H (join r s)) b)) :
    RR.Internal.Positive H := by
  obtain ⟨k,z⟩ := p
  refine ⟨plus b (S k),fun g => z ?_⟩
  apply ((u (S k)).either (single_section false g)).sub
  exact fun r a => or_iff_not_imp_left.mpr fun e => (not_not.mp e) a

theorem indexed_join
    (h : RankRow (β r) (Δ r) m t v i s)
    (a : TLe (join x r) (present (β r) (Δ r) t)) (q : TLe v (join f r)) :
    ∃ j, IndexedRun β Δ x f m (lo (hi i)) j (join r s) := by
  apply RankRow.indexed (t:=t) (v:=v)
  · rw [pair_join,seed_join]; exact h
  · rw [pair_join,seed_join]
    exact join_le ((join_l x r).trans (a.trans (join_l _ _)))
      (join_le ((join_r x r).trans (a.trans (join_l _ _))) (join_r _ _))
  rw [seed_join]
  exact join_le (q.trans (join_le (join_l _ _) ((join_l r s).trans (join_r _ _))))
    ((join_r r s).trans (join_r _ _))

theorem RankData.indexed_positive (h : RankData F o L i u β Δ)
    (d : DegreeMap F) (e : F x = degree f) (a : AdjoinsAE F x)
    (q : ∀ r, degree (join x r) = degree (u (α r)))
    (p : RR.Internal.Positive (fun r => Pooled o (β (α r)) (Δ (α r)) m)) :
    RR.Internal.Positive (fun z => ∃ j,
      IndexedRun (β ∘ α) (Δ ∘ α) x f m (lo (hi (lo i))) j z) := by
  apply nested_positive p (S (lo (hi i)))
  apply AE.mono a
  intro r b l
  obtain ⟨t,z,v,j,y,g,w⟩ := h.point (α r)
  have k : m = z := o.antisymm _ _ (l.2 _ g.1) (g.2 _ l.1)
  subst z
  have A := ((degree_eq _ _).mp (q r)).1
  rw [j] at A
  have B := ((degree_eq _ _).mp (y.symm.trans
    ((d.2.2 _ _ (q r)).symm.trans (b f e)))).1
  intro t₀
  exact near_mass w.2.2 (t₀.sub fun s j₀ => indexed_join (β:=β ∘ α) (Δ:=Δ ∘ α) j₀ A B)

/-- Any uniformly readable presentation of the outer input can be used.
This includes a later coding tape if the schedule requires one. -/
theorem RankData.sample (h : RankData F o L i u β Δ) (ad : AD M) (d : DegreeMap F)
    (e : F x = degree f) (a : AdjoinsAE F x) (c : EffectivelyClosed x (poolGraph β Δ))
    (y : Recovery.Reader x α) (z : Field (fun r => (α r).v))
    (v : ∀ r, TLe (join x r) (α r)) (q : ∀ r, degree (join x r) = degree (u (α r))) :
    ∃ m P l k b, Recovery.MarkAt o.Lex x m ∧ ¬Thin (fun s => ¬OpenAt P 0 s) b ∧
      ∀ J : Weighted.Catalog x, J.count = orderLimit →
        Weighted.Piece P x f J l k (orderProcess (β ∘ α) (Δ ∘ α) m (lo (hi (lo i)))) := by
  obtain ⟨m,r,p⟩ := h.outer_mark c y v
  have l := h.indexed_positive d e a q p
  have fld (γ : Real M → Real M) (g : Field (fun r => (γ r).v)) :
      Field (fun r => ((γ ∘ α) r).v) := by
    apply field_of_def
    intro Γ A X s
    have k : RV A (fun t => α (X t)) := z.graph s
    exact g.graph k
  have chart : OpenChart (β ∘ α) (Δ ∘ α) := by
    refine ⟨fun t => h.valid.1 _,fun t n => ?_⟩
    obtain ⟨j,u⟩ := h.valid.2 (α t) n
    obtain ⟨b,_,w⟩ := y.window
    exact ⟨b j,fun T t' => u (α T) (w _ _ _ t')⟩
  obtain ⟨P,j,k,b,g,w⟩ := order_piece ad (fld β h.bases) (fld Δ h.charts) chart l
  exact ⟨m,P,j,k,b,r,g,w⟩

end MartinLR
