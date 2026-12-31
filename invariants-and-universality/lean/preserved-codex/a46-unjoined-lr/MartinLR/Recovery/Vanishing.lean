import MartinLR.Recovery.VertexTail
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Rounding FirstJump.Coding.Internal
open FirstJump.Majorants.Internal.L2 (list)
open Listing.Lottery.Shift.Energy (ind ind_mass indM point measured_in)
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}
open Signed
variable {H : N M → Real M → N M → Fn M} {m₀ : N M}

theorem persist {h : Real M} (a : GridDef H) (v : ¬ Later (Low H y h d)) (L : N M) :
    ∃ m r, ∀ k, r ≤ k → times (pow (unitDepth k)) L ≤
      stretch (byHidden H y m k (address k h)) d := by
  apply D.ind (r:=fun L => ∃ m r, ∀ k, r ≤ k → times (pow (unitDepth k)) L ≤
      stretch (byHidden H y m k (address k h)) d) _ _ _ L
  · let t := Num.norm (V.root M)
    apply D.exN
    apply D.exN
    apply D.allN
    let m := (Num.norm (V.last (base M))).up.up
    let r := (Num.norm (V.last (base M).up)).up
    let k := Num.norm (V.last (base M).up.up)
    exact (r.le k).imp ((timesD (powerD ((k.add (k.add k)).add (depthD k)))
      t.up.up.up).le (stretchD (byHiddenD a (RV.const y) m k (addressD k (RV.const h)))
       (Num.const d)))
  · exact ⟨0,0,fun k _ => by rw [times_zero];exact zle _⟩
  rintro i ⟨m,r,w⟩
  have u : ∃ n r₀, m ≤ n ∧ ∀ k, r₀ ≤ k → pow (unitDepth k) ≤ stretch (term H y h n k) d := by
    apply Classical.byContradiction
    intro e
    apply v
    refine ⟨m,fun n l r₀ => ?_⟩
    apply Classical.byContradiction
    intro b
    exact e ⟨n,r₀,l,fun k q => le_of_lt ((total _ _).resolve_left
      (fun t => b ⟨k,q,t⟩))⟩
  obtain ⟨n,r₀,l,b⟩ := u
  refine ⟨S n,plus r r₀,fun k t => ?_⟩
  rw [byHidden_succ a,times_s,stretch_add]
  have p := ll (w k (ll (leP ..) t)) (stretch_mono d (byHidden_mono a y k (address k h) l))
  exact ll (monoL _ p) (monoR _ (b k (ll (by rw [comm];exact leP ..) t)))

theorem vanishing {h : Real M} (a : GridDef H) (v : FiniteSum H y h) (d : N M) :
    Later (Low H y h d) := by
  obtain ⟨j,b⟩ := v
  apply Classical.byContradiction
  intro e
  obtain ⟨m,r,w⟩ := persist a e (S (pow (plus j d)))
  obtain ⟨k,l,p⟩ := b m r
  have u := ll (w k l) (stretch_mono d p)
  have r : stretch (pow (plus (unitDepth k) j)) d =
      times (pow (unitDepth k)) (pow (plus j d)) := by
    rw [times_pow,scaled_pow (plus j d),pow,stretch_assoc,stretch_assoc]
    rfl
  rw [r] at u
  exact nlt (Triangle.prod_cancel (pow_pos _) u) (next _)

end MartinLR.Recovery.Hidden
