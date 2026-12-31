import CohenInternal.Averaging
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Reading Listing.Lottery Listing.Lottery.Shift

variable {F₀ : N M → N M → Prop} {r t h l b₀ : N M}

variable {D₀ D₁ : N M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}

open Representation (indexed)
variable {L₀ : Series M} {u c₀ a₁ : N M}

def CatTicketMiss (p : Op M) (B : Real M) (n w q : N M) :=
  ¬∃ G, InCyl G (look w n) ∧ Hits p (graph (join B G)) q

def MixTicketMiss (p : Op M) (B : Real M) (n w q : N M) :=
  ¬∃ G, InCyl G (look w n) ∧
    Majority (look w (S n)) (fun R => Hits p (graph (join (join B G) R)) q)

def Beats (L₀ : Series M) (j w n : N M) (F : N M → Prop) :=
  ∃ h, ∀ k, h ≤ k → Rare (L₀.tickets k) (accuracy n) (fun i => F (L₀.args j w k i))

theorem suffix_cat {s : N M} (l : EndsCL W n U)
    (h : ∀ q (B : Real M), OpenCode (look s (S n)) q B ↔ Hits p (graph B) q)
    (g : ∀ i, i < S n → Gate U i (look s i) (look s (S i))) :
    Beats L₀ j u n (CatTicketMiss p B n u) ↔ Later L₀ j u (look s n) (accuracy n) B := by
  have t (q) := (g n (next _)).category l.2.1 q B
  unfold Beats Later Loses
  simp only [CatTicketMiss,t,h,Series.args,hi_cp]

theorem suffix_mix {s : N M} (l : EndsCL W n U)
    (h : ∀ q (B : Real M), OpenCode (look s (S (S n))) q B ↔ Hits p (graph B) q)
    (g : ∀ i, i < S (S n) → Gate U i (look s i) (look s (S i))) :
    Beats L₀ j u n (MixTicketMiss p B n u) ↔ Later L₀ j u (look s n) (accuracy n) B := by
  have t (q) := (g n (IU823FO.trans (next n) (next _))).category l.2.1 q B
  have y := (g (S n) (next _)).measure l.2.2
  unfold Beats Later Loses
  simp only [MixTicketMiss,t,y,h,Series.args,hi_cp]

theorem blocked_series (ad : AD M) (a : High W n u E) (l : EndsCL W n U) (z : n ≤ m)
    (f : ¬∃ t, Accepted U m p (cp (cp j t) u) A) (L₀ : Series M)
    {s : N M} (h : ∀ q (B : Real M), OpenCode (look s m) q B ↔ Hits p (graph B) q)
    (g : ∀ i, i < m → Gate U i (look s i) (look s (S i))) :
    ∃ T, E T ∧ ¬Later L₀ j u (look s n) (accuracy n) (bank A T n n) := by
  apply byContradiction;intro r
  obtain ⟨t,b⟩ := Later.win (average_later ad a s A (l.gates g z)
    (L₀:=L₀) (j:=j) (fun T v => not_not.mp (fun c => r ⟨T,v,c⟩)))
  obtain ⟨H,o,d⟩ := section_exists h g (cp (cp j t) u)
  exact f ⟨t,H,o,(d _ _).mpr b⟩

end CohenWords.Internal
