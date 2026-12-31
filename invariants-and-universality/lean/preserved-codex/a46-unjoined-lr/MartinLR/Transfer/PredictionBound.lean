import MartinLR.Transfer.Interval

/-! The single fixed-input tape null set, simultaneous over all
programs, identifiers, exponents, widths and draw numbers. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

namespace Signs
open Prediction Spacing
variable {f : Fn M} {i e m d r h : N M} {x : Real M}

def row (f : Fn M) (e i r h d b : N M) :=
  f (cp e (cp i (cp r (cp h (cp d b)))))

def project (a : Real M) (e i r h d : N M) :=
  lane d (lane h (lane r (lane i (lane e a))))

theorem rowD (a : Inside f) (e i r h d) : Inside (row f e i r h d) :=
  graph_exists ((FnV.fixed a).call ((Num.const _).cp ((Num.const _).cp
    ((Num.const _).cp ((Num.const _).cp ((Num.const _).cp (Num.norm (V.root M))))))))

theorem project_eq {P : N M → Prop} (u : LocalPred M P) (a : Inside f) (e i r h d) :
    project (watch P f) e i r h d = watch P (row f e i r h d) := by
  have w (g : Fn M) (s : Inside g) : Inside (flag P g) :=
    graph_exists (Num.cond (u ((FnV.fixed s).call (Num.norm (V.root M))))
      (Num.const _) (Num.const _))
  apply Real.by_bit
  intro j
  simp only [project,lane_bit,watch,(w f a).bit_tape,(w _ (rowD a e i r h d)).bit_tape]
  rfl

def Passed (f : Fn M) (e i r h d : N M) (x : Real M) :=
  ∃ L Y V n b B w width t D k scores track,
    Interval L Y V n b B w D ∧
    Tape L Y V n b w width t D x (row f e i r h d) k scores ∧
    Inside track ∧ track 0=parent L D (midAt w 0) ∧
    (∀ j, j<n → track (S j)=nextWord L Y V b w j (track j)) ∧
    quota (scale i r h) ≤ tally (trackCount (row f e i r h d) k track x) n

def Repeated (f : Fn M) (x : Real M) :=
  ∃ e, ∀ b, ∃ i, b<i ∧ ∃ r h d, d<draws (scale i r h) ∧ Passed f e i r h d x

theorem occurrence (a : Inside f) (p : Passed f e i r h d x)
    (j : d<draws (scale i r h)) :
    Group (lane e (watch wager f)) (lane e (watch predict f)) i x := by
  obtain ⟨L,Y,V,n,b,B,w,width,t,D,k,scores,track,v,g,u,init,link,many⟩ := p
  refine ⟨r,h,d,j,?_⟩
  change Win (project (watch wager f) e i r h d) (project (watch predict f) e i r h d) _ _
  rw [project_eq wagerD a,project_eq predictD a]
  exact interval_win v g (rowD a _ _ _ _ _) u init link many

theorem rare (ad : AD M) (a : Inside f) (m : N M) : Thin (Repeated f) m := by
  apply (exceptional_null ad (watch wager f) (watch predict f) m).sub
  rintro x ⟨e,w⟩
  refine ⟨e,fun b => ?_⟩
  obtain ⟨i,t,r,h,d,j,p⟩ := w b
  exact ⟨i,t,occurrence a p j⟩

/-- Any family of attaining tapes of positive outer measure retains
positive outer measure after discarding these repeated successes. -/
theorem survivors (ad : AD M) (a : Inside f) {E : Real M → Prop}
    (u : RR.Internal.Positive E) :
    RR.Internal.Positive (fun x => E x ∧ ∀ e, ∃ b, ∀ i, b<i →
      ∀ r h d, d<draws (scale i r h) → ¬Passed f e i r h d x) := by
  obtain ⟨n,p⟩ := u
  refine ⟨S n,fun v => p ?_⟩
  apply ((rare ad a (S n)).either v).sub
  intro x g
  by_cases y : Repeated f x
  · exact .inl y
  right
  refine ⟨g,fun e => ?_⟩
  apply Classical.byContradiction
  intro t
  refine y ⟨e,fun b => ?_⟩
  apply Classical.byContradiction
  intro k
  exact t ⟨b,fun i l r h d j s => k ⟨i,l,r,h,d,j,s⟩⟩

end Signs
end MartinLR.Transfer

