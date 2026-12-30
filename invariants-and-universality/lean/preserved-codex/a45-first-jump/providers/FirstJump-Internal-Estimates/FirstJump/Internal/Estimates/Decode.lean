import FirstJump.Internal.Estimates.Truth
import FirstJump.Internal.Estimates.Repack
import FirstJump.Majorants.ShiftedAdapter
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Coding.Internal RR.Internal.Reading
variable {H : N M → Real M → N M → Fn M}
variable {T Z : Real M → Real M} {t : Frame M} {q : Selector M}
  {n d k : N M} {x : Real M} {a : Dyad M}
open FirstJump.Scalar.Internal FirstJump.Majorants.Internal
variable {G : Real M → Fn M} {β : Real M → Real M} {row lev : Fn M}
  {E X Y W : Real M} {ℓ : N M}
open RR.Internal RR.Internal.Cubical

variable {r m j : N M}
open FirstJump.Coding.Internal (plan)

open FirstJump.PackedInternal (read selected exponent selected_iff)
open FirstJump.Internal.Shifted (Selection tables chartRow chartRow_in lev_chartRow)
open FirstJump.SlackInternal (two)
variable {F : Real M → M.obj} {f C τ μ : Real M → Real M}
  {p a z : N M} {I : Γ → N M} {B : Real M}


def exactRead (a w : N M) :=
  let b := look (hi (hi a)) w
  if lo b = 1 then Cyl (IU8114.sample (hi b)) (lo a)
    else Cyl (IU8114.sample w) (S (lo a))

def representsTable (a b : N M) :=
  ∀ r : Real M, look b (Cyl r (lo (hi a))) = exactRead a (Cyl r (lo (hi a)))

def asSelector (a b : N M) : Selector M := ⟨lo a,lo (hi a),b⟩

theorem exactReadD {J : Γ → N M} (i : Num A I) (j : Num A J) :
    Num A (fun z => exactRead (I z) (J z)) :=
  let w := i.hi.hi.look j
  Num.cond (w.lo.eq (Num.const 1)) (cylD (sampleD w.hi) i.lo) (cylD (sampleD j) i.lo.s)

theorem representsD {J : Γ → N M} (i : Num A I) (j : Num A J) :
    D A (fun z => representsTable (I z) (J z)) := by
  apply D.allR
  let y := cylD (RV.view (V.last A)) i.up.hi.lo
  exact (j.up.look y).eq (exactReadD i.up y)

theorem has_table (a : N M) : ∃ b, representsTable a b :=
  Selector.tabulate (lo a) (lo (hi a))
    (graph_exists (exactReadD (Num.const a) (Num.norm (V.root M))))

theorem live_hit {b : N M} (t : representsTable a b) {r u : Real M}
    (g : selected a r u) : (asSelector a b).Hit r u := by
  obtain ⟨k,e⟩ := (selected_iff a r u).mp g
  change look b (Cyl r (lo (hi a))) = Cyl u (lo a)
  rw [t r]
  unfold exactRead
  unfold PackedInternal.read at k
  dsimp only
  rw [ite_eq_left k]
  exact cyl_eq e

theorem live_match {b : N M} (t : representsTable a b)
    (w : HitInternal.Matches (action W) a) : (asSelector a b).Matches (action W) := by
  intro i
  apply empty_price
  intro r p
  obtain ⟨⟨y,u⟩,v⟩ := p
  change look b (Cyl r (lo (hi a))) = Cyl y (lo a) at u
  change look b (Cyl r (lo (hi a))) ≠ Cyl (action W r) (lo a) at v
  rw [t r] at u v
  change (if lo (read a r) = 1 then Cyl (IU8114.sample (hi (read a r))) (lo a)
    else Cyl (IU8114.sample _) (S (lo a))) = _ at u
  by_cases h : lo (read a r) = 1
  · apply v
    change (if lo (read a r) = 1 then Cyl (IU8114.sample (hi (read a r))) (lo a)
      else Cyl (IU8114.sample _) (S (lo a))) = _
    rw [ite_eq_left h,w r h]
    exact (cyl_eq (agreeCyl (sample_mem _))).symm
  rw [ite_eq_right h] at u
  have l := congrArg lo u
  simp only [Cyl,lo_tab] at l
  exact ir _ (l ▸ next (lo a))

end FirstJump.Internal.Estimates
