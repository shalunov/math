import FirstJump.Coding.Internal.Summable
import RR.ModelPrefixMass
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Coding.Internal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4200
variable {s f : Fn M} {x y r t R : Real M} {n m d i j l k : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}
open IU8114 RR.Internal RR.Internal.Rounding
variable {a b c e p q u z w B : N M} {g h : Fn M}
variable {P Q : N M → Prop} {G : Γ → Fn M}
variable {H : N M → Real M → N M → Fn M}
variable {Z : N M → Real M} {Z' : Γ → N M → Real M}
open Listing.Lottery (Coins pile pile_card)
open Listing.Lottery.Grid (digit digit_get digitD draw_design)
open Listing.Lottery.Shift.Energy (point point_id point_eq pointD patch patch_bit patchD
  tickets ticket_card cond Measured Window)

variable {φ : Real M → N M} {c₀ : Coins m}

/-- Use the public A.4.3 finite fair space directly. -/
def fair (p : N M) : Coins (pow p) := ⟨p,words p,words_spec p⟩

def combine (p j i k : N M) := extTape (point (fair p) i) p j k

theorem combineD (p j : N M) (i : Num A I) (k : Num A J) :
    RV A (fun z => combine p j (I z) (J z)) :=
  extD (pointD (fair p) i) (Num.const _) (Num.const _) k

theorem firstDigit (h : i < pow p) (j k : N M) :
    digit (fair p) (combine p j i k) = i :=
  (draw_design h _).mpr (ext_pre _ _ _ _)

theorem secondDigit (p i : N M) (h : k < pow j) :
    digit (fair j) (Exit.tail (combine p j i k) p) = k := by
  rw [combine,extTape,branch_post]
  exact point_id (fair _) h

theorem combine_point (t : Real M) (p j : N M) :
    Agree (combine p j (digit (fair p) t) (digit (fair j) (Exit.tail t p))) t (plus p j) := by
  apply prefix_eq
  · intro i h
    exact (ext_pre _ _ _ _ i h).symm.trans (point_eq (fair p) t i h)
  rw [combine,ext_read _ _ (digit_get (fair j) _).1,word_eq]
  exact (digit_get (fair j) _).2

theorem patch_ext (t u : Real M) (p j : N M) :
    Agree (patch p t u) (extTape t p j (digit (fair j) (Exit.tail u p))) (plus p j) := by
  apply prefix_eq
  · intro i h
    rw [patch_bit,ite_eq_left h]
    exact ext_pre _ _ _ _ _ h
  have e : Exit.tail (patch p t u) p = Exit.tail u p := by
    apply Real.by_bit
    intro i
    rw [Exit.tail_bit,Exit.tail_bit,patch_bit,ite_eq_right (nlt (leP _ _))]
  rw [ext_read _ _ (digit_get (fair j) _).1,word_eq,e]
  exact (digit_get (fair j) _).2.symm

def ticketMap (c : Coins m) (p j z : N M) :=
  cp (digit c (combine p j (lo z) (lo (hi z)))) (hi (hi z))

theorem ticket_in (c : Coins m) (p j : N M) : Inside (ticketMap c p j) :=
  let i := Num.norm (V.root M)
  graph_exists ((digitD c (combineD p j i.lo i.hi.lo)).cp i.hi.hi)

theorem ticket_eq (c : Coins m) (p j i k b : N M) :
    ticketMap c p j (cp i (cp k b)) = cp (digit c (combine p j i k)) b := by
  rw [ticketMap,lo_cp,hi_cp,lo_cp,hi_cp]

theorem digit_reflect (w : c₀.width = plus p j)
    (hi : i < pow p) (hk : k < pow j) (hu : u < pow p) (hv : l < pow j)
    (h : digit c₀ (combine p j i k) = digit c₀ (combine p j u l)) :
    i = u ∧ k = l := by
  have g : Agree (combine p j i k) (combine p j u l) (plus p j) := by
    have a := point_eq c₀ (combine p j i k)
    have b := point_eq c₀ (combine p j u l)
    rw [h,w] at a
    rw [w] at b
    exact fun i e => (a i e).symm.trans (b i e)
  constructor
  · have t : digit (fair p) (combine p j i k) = digit (fair p) (combine p j u l) := by
      unfold digit
      rw [cyl_eq (n:=(fair p).width) (g.mono (leP _ _))]
    rwa [firstDigit hi,firstDigit hu] at t
  have t : digit (fair j) (Exit.tail (combine p j i k) p) =
      digit (fair j) (Exit.tail (combine p j u l) p) := by
    unfold digit
    rw [cyl_eq (n:=(fair j).width) (Exit.tail_agree g)]
  rwa [secondDigit _ _ hk,secondDigit _ _ hv] at t

def freshTickets (t : Real M) (p j : N M) (φ : Real M → N M) :=
  pile (pow j) (fun i y => y < φ (extTape t p j i))

theorem fresh_card (t : Real M) (p j : N M) (h : Measured φ) :
    Card (pile (pow p) (fun _ => freshTickets t p j φ))
      (stretch (accum (fun i => φ (extTape t p j i)) (pow j)) p) := by
  have u : SeqDef M (fun i y => y < φ (extTape t p j i)) :=
    fun i y => y.lt (h (extD (RV.const t) (Num.const p) (Num.const j) i))
  have l : Inside (fun i => φ (extTape t p j i)) :=
    graph_exists (h (extD (RV.const t) (Num.const p) (Num.const j) (Num.norm (V.root M))))
  have v : Card (freshTickets t p j φ) (accum (fun i => φ (extTape t p j i)) (pow j)) :=
    pile_card u l (fun _ _ => Listing.segment_card _)
  rw [← sum_const]
  exact pile_card (fun _ z => Listing.Lottery.pileD u (Num.const (pow j)) z)
    (const_in _) (fun _ _ => v)

/-- Full A.4.3 conditional mass equals the sum over fresh extensions
multiplied by the number of discarded past words. -/
theorem conditional_mass (c : Coins m) (w : c.width = plus p j)
    (t : Real M) (h : Measured φ) (g : Window (plus p j) φ) :
    cond c φ p t = stretch (accum (fun i => φ (extTape t p j i)) (pow j)) p := by
  apply Card.eq (ticket_card c (F:=fun y => φ (patch p t y))
    (fun y => h (patchD (Num.const _) (RV.const _) y)))
  apply Card.map (fresh_card t p j h) (ticket_in c p j)
  · rintro _ _ ⟨i,_,hi,⟨k,b,hk,_,rfl⟩,rfl⟩ ⟨u,_,hu,⟨l,z,hl,_,rfl⟩,rfl⟩ e
    rw [ticket_eq,ticket_eq] at e
    obtain ⟨eq1,rfl⟩ := cp_inj e
    obtain ⟨rfl,rfl⟩ := digit_reflect w hi hk hu hl eq1
    rfl
  intro x
  constructor
  · rintro ⟨i,b,hi,hb,rfl⟩
    let y := point c i
    let u := digit (fair p) y
    let k := digit (fair j) (Exit.tail y p)
    have e : digit c (combine p j u k) = i := by
      apply (draw_design hi _).mpr
      rw [w]
      exact fun i l => (combine_point y p j i l).symm
    refine ⟨cp u (cp k b),⟨u,_,(digit_get _ _).1,⟨k,b,(digit_get _ _).1,?_,rfl⟩,rfl⟩,?_⟩
    · change b < φ (extTape t p j (digit (fair j) (Exit.tail y p)))
      rw [← g _ _ (patch_ext t y p j)]
      exact hb
    rw [ticket_eq,e]
  rintro ⟨_,⟨i,_,hi,⟨k,b,hk,hb,rfl⟩,rfl⟩,rfl⟩
  rw [ticket_eq]
  refine ⟨_,b,(digit_get _ _).1,?_,rfl⟩
  have a := point_eq c (combine p j i k)
  rw [w] at a
  have e : digit (fair j) (Exit.tail (point c (digit c (combine p j i k))) p) = k := by
    have z := cyl_eq (n:=(fair j).width) (Exit.tail_agree a)
    have r := secondDigit p i hk
    unfold digit at r z ⊢
    rwa [z]
  dsimp only
  rw [g _ _ (patch_ext t _ p j),e]
  exact hb

end FirstJump.Coding.Internal
