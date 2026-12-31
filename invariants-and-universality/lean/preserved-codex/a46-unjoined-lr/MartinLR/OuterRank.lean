import MartinLR.RankData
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

open FirstJump.Minima.Internal (evenD oddD split_agree)

/-! Closed graph of all permitted marked arrays. The graph code is
chosen before the new input and before the two sample tapes. -/

def poolGraph (β Δ : Real M → Real M) (z : Real M) :=
  Recovery.Envelope (β (oddPart z)) (Δ (oddPart z)) Survivor (evenPart z)

theorem RankData.closed (h : RankData F o L i u β Δ) :
    ∃ w, EffectivelyClosed w (poolGraph β Δ) := by
  have d : Region M (fun z => ¬poolGraph β Δ z) := by
    intro Γ C X t
    have a : RV C (fun z => β (oddPart (X z))) := h.bases.graph (oddD t)
    have b : RV C (fun z => Δ (oddPart (X z))) := h.charts.graph (oddD t)
    exact (Recovery.envelopeD (Recovery.ec_region (survivor_closed (blank M))) a b (evenD t)).neg
  have v : Overt (fun z => ¬poolGraph β Δ z) := by
    intro z t
    obtain ⟨n,e⟩ := Recovery.envelope_graph (survivor_closed (blank M)) t
    obtain ⟨k,j⟩ := h.valid.2 (oddPart z) n
    refine ⟨ev (plus k n),fun y a => ?_⟩
    obtain ⟨b,g⟩ := split_agree a
    obtain ⟨c,w⟩ := j (oddPart y) (g.mono (leP _ _))
    exact e _ _ _ c w (b.mono (leQ _ _))
  obtain ⟨U,e⟩ := solo_open d v
  exact ⟨U,U,TLe.refl _,fun z => (not_not (a:=poolGraph β Δ z)).symm.trans (not_congr (e z).symm)⟩

def outerGraph (β Δ α : Real M → Real M) (z : Real M) :=
  poolGraph β Δ (join (evenPart z) (α (oddPart z)))

theorem rank_section (β Δ α : Real M → Real M) (r : Real M) :
    Recovery.SectionAt (outerGraph β Δ α) r = Recovery.Envelope (β (α r)) (Δ (α r)) Survivor := by
  funext z
  simp only [Recovery.SectionAt,outerGraph,poolGraph,even_join,odd_join]

theorem RankData.outer_mark (h : RankData F o L i u β Δ) (d : EffectivelyClosed x (poolGraph β Δ))
    {α : Real M → Real M} (a : Recovery.Reader x α) (v : ∀ r, TLe (join x r) (α r)) :
    ∃ z, Recovery.MarkAt o.Lex x z ∧
      RR.Internal.Positive (fun r => Pooled o (β (α r)) (Δ (α r)) z) := by
  let G := outerGraph β Δ α
  have c : EffectivelyClosed x G := by
    have e : Recovery.Reader x (fun z => α (oddPart z)) := by
      have j := (Recovery.Reader.self x).odd
      obtain ⟨l,p,q⟩ := a.window
      obtain ⟨n,b,t⟩ := j.window
      exact ⟨fun w => a.scans (j.scans w),_,b.ap p,fun _ _ _ h => q _ _ _ (t _ _ _ h)⟩
    exact ((Recovery.Reader.self x).even.weave e).pull d
  have t (r) : ∃ z, Recovery.Least o.Lex (Recovery.SectionAt G r) z ∧ MartinLof (join x r) z := by
    obtain ⟨s,m,w,y,_,p,q⟩ := h.point (α r)
    have l := (v r).trans (h.chosen.above (α r))
    rw [y] at l
    exact ⟨m,by unfold G; rw [rank_section]; exact p,random_down l q.2.1⟩
  obtain ⟨r,q⟩ := Recovery.outside_ne x
  obtain ⟨m,g,_⟩ := t r
  obtain ⟨z,l⟩ := o.compact_minimum (Recovery.union_closed c) ⟨m,r,g.1,q⟩
  have j (r) (_ : Recovery.Outside x r) (k : Recovery.Least o.Lex (Recovery.SectionAt G r) z) :
      MartinLof (join x r) z := by
    obtain ⟨y,w,u⟩ := t r
    rw [o.antisymm _ _ (k.2 _ w.1) (w.2 _ k.1)]
    exact u
  obtain ⟨w,b,p⟩ := Recovery.outer_attainment c l j
  refine ⟨z,w,b,fun f => p (f.sub ?_)⟩
  intro r u
  have s := Recovery.outer_section l u
  unfold G at s
  rw [rank_section] at s
  exact s

end MartinLR
