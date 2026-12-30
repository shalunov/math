import B2InsideAll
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

variable {I : V.obj → Prop} {b₀ : Prop}

theorem payoffInput.firstStrategy (d : Grid V π) (t : DyadicAgreement V)
    (a : closedTests V A) (e : vertical V A) (l : ContinuousBits V f)
    (r : ContinuousBits V k) (p : payoffInput V I Q π A f k R b₀) (v : won V R) :
    ∃ z, leadPlay V z ∧ ∀ y, V.mem y (C V) →
      comparisonGame V π A f k b₀ (V.app z y) y := by
  rcases v with ⟨z,h,w⟩ | ⟨z,h,w⟩
  · exact ⟨z,h,fun _ m => (p.1.2 _ _ (h.1.2 _ m).1 m).mp (w _ m)⟩
  exact (comparisonGame.reply d t a e (continuous_borel l) (continuous_borel r) p.1 h w).elim

theorem jointPlayers.verdict (p : jointPlayers V I Q H π A f k R N)
    (d : Grid V π) (t : DyadicAgreement V) (a : closedTests V A) (e : vertical V A)
    (u : V.sub A Q) (v : won V R) (w : won V N) : planeBorel V A := by
  obtain ⟨_,l,r⟩ := p.positive.firstStrategy d t a e p.left p.right v
  obtain ⟨_,m,n⟩ := p.negative.firstStrategy d t a e p.left p.right w
  obtain ⟨_,q⟩ := joined.exists d p.pairs
  apply q.plane d p.pairs u p.chart
  apply souslin_event d l.continuous m.continuous
  · exact fun _ h => (iff_of_eq (iff_true _)).symm.trans (r _ h).symm
  exact fun _ h => (iff_of_eq (iff_false _)).symm.trans (n _ h).symm

end IU13B2.Dyadic.InternalTree.Loom
