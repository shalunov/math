import MartinLR.Passage.Error
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}

variable {H : Reports M} {P : Return M} {G : Process M} {c₀ : Coins m}
variable {r : Real M} {k₀ d₀ : N M} {F U : Process M}

/-- A realization uses the same ordering distributions for all words
and cutoffs. The histogram here is computed from the terminal orders. -/
structure Empirical (B : Real M) (H : Reports M) (G : Process M) (c : Coins m)
    (t n : N M) : Prop where
  data : ∃ F U k d, FiniteLaw c F U n k d ∧
    (∀ y, Reading.leftIn B c.width y → G n y < k) ∧
    (∀ i w l x, i ≤ n → n ≤ l → l ≤ t →
      (H n i w l x ↔ lists U n k (plus d c.width) i w l x)) ∧
    ∀ l x, n ≤ l → l ≤ t → ∃ E, Discrepancy
      (scaledHist c (Reading.leftIn B c.width) (G n) l x d)
      (look (U l x)) E n k (plus d c.width)

def Presentation (B X : Real M) (P : Return M) (H : Reports M) (C : N M) :=
  ∀ t, ∃ m, ∃ c : Coins m, ∃ G, Sampled B X P G c C t ∧
    ∀ n, n < t → Empirical B H G c t n

theorem times_size (c : Coins m) (d : N M) :
    pow (plus d c.width) = stretch m d := by
  have z : m = pow c.width := Card.eq (P:=Level c.width)
    ⟨_,(look_in c.list).repr.choose_spec ▸ c.full⟩ (level_count _)
  rw [congrArg (fun x => stretch x d) z,comm,pow,pow,stretch_assoc]

theorem stretch_six (x k : N M) : six (stretch x k) = stretch (six x) k := by
  simp only [six,ev,stretch_add]
theorem stretch_eight (x k : N M) : eight (stretch x k) = stretch (eight x) k := by
  simp only [eight,ev,stretch_add]
theorem stretch_twenty (x k : N M) : twenty (stretch x k) = stretch (twenty x) k := by
  simp only [twenty,ten,eight,ev,stretch_add]

theorem Empirical.read (a : Empirical B H G c₀ t n) (d : Sampled B X P G c₀ C t)
    (u : finished P t n r)
    (b : six m < eight (cond c₀ (ind (Reading.leftIn B c₀.width)) (P.time n r) r)) :
    times m (rawCut H P n r) ≤
      twenty (halted c₀ (payout P G B c₀.width t) (limitTime P t) n r) := by
  obtain ⟨F,U,k,j,law,q,h,y⟩ := a.data
  obtain ⟨E,c⟩ := y (P.time n r) r (P.after n r u.1) u.2
  have p : eligible H P n r = admits (look (U (P.time n r) r)) n k (plus j c₀.width)
      (P.word n r) := funext fun i => propext
    (and_congr_right fun v => h _ _ _ _ v (P.after _ _ u.1) u.2)
  obtain ⟨_,_,a⟩ := law.cells (P.time n r) r (P.after _ _ u.1) (ll u.2 d.large)
  have g := c.bound a (P.valid _ _ u.1)
  rw [hist_size c₀ (Reading.leftR _ _) (Scalar.row d.code n) q,
    hist_fee c₀ (Reading.leftR _ _) (Scalar.row d.code n) q,
    times_size,stretch_six,stretch_eight,stretch_twenty] at g
  have v := g (stretch_lt j b)
  rw [times_comm _ (stretch m j),times_shift] at v
  rw [return_cell P u,rawCut,exponent,p]
  exact cancel_stretch v

theorem Presentation.realized (p : Presentation B X P H C) : Realized H := by
  intro t
  obtain ⟨m,c,G,b,u⟩ := p t
  refine ⟨m,c,b.large,fun n z => ?_⟩
  obtain ⟨F,U,k,d,v,_,e,_⟩ := (u n z).data
  exact ⟨F,U,k,d,v,fun i w l x r s q => (e i w l x r s q).mp⟩

end MartinLR.Weighted
