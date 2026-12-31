import MartinLR.Transfer.NumericDraw
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
open Register Register.Sequence
variable {m' n' q' : N M}
open CDF.Kernel
variable (key : Computes C.o (IU823FO.bit C.K))
variable {S' U'' : Fn M}
namespace Forecast
variable {R R'₀ : Real M} {R₂ R₃ : Γ → Real M} {δ : Fn M} {V' : N M → Move M}
variable {R₄ R₅ : Γ → Real M}
variable {d₁ x₁ : Real M} {E : Real M → Prop} {e₁ : N M}
variable (L : Reports.Slots x₁ d₁ E e₁)
open IU8114.Finite
variable {F : Real M} {name : N M}
namespace Numeric
variable {P : N M → Prop} {W V₀ : Γ → Fn M}

include eq key
theorem ready (ac : Computes C.o f)
    (g : Allocation.Safe J (J.observer B v v' y') D T k c x t j l z)
    (s : i<lanesAt J (lo x)) {p' : Prop}
    (pd : p' → ActualWin J (J.observer B v v' y') D T k c x t j l z
      (look (look (packet J f (lo x)) l) z) i) :
    ReadyAt C.K D T (report J (J.observer B v v' y')) f
      (named J (lo x) j) (pos J (lo x) l z i) p' := by
  let O := J.observer B v v' y'
  let m := pos J (lo x) l z i
  have q := Book.ticket J O g.1
  have a := Slots.entry J O q
  have w : ActionAt J O T m (lo x) j l z i := ⟨a,s,rfl⟩
  have b := label J O y' key w
  refine ⟨b.1,b.2,value_le J O y' key m _ _,?_,?_⟩
  · have a := (running J O y' key f _ _ _).mp b.1
    rw [(read_program J O y' key a T).rate]
    exact (sound J v v' y' eq _ _ _ a).large
  intro Z R D' d rand t₀ u p
  have i' := s
  rw [lanes J q.visit] at i'
  have e : hi (value (report J O m) T T)=data J O k c x t j l z (Allocation.phase J O T (lo x) j) i
      (sampleRank c (lo x) (rankStart J O (lo x) j) i T) T := by
    obtain ⟨f,r,u,t⟩ := real_call J q.visit
    rw [value_eq J O y' key,read_frame J O w,hi_cp,f,r,u,t]
  obtain ⟨a',b',c',g'⟩ := sign_result J O (σ:=look (look (packet J f (lo x)) l) z)
    (Visits.ordered J B v v' y' k) g i' _ e u rand p t₀
  exact ⟨a',b',c',fun y => g' (pd y) (packet_read J O ac a s)⟩

theorem scores (ad : AD M) (y : MartinLof Y T)
    (t : Late J (J.observer B v v' y') D T) :
    Scores C.K Y D T (report J (J.observer B v v' y')) := by
  let O := J.observer B v v' y'
  have g : TLe C.K Y := by rw [y'] at key;exact key
  intro f ac i
  rw [←y'] at ac
  obtain ⟨b,p⟩ := late_count J v v' y' eq ad g y (packetPC J ac) t
  let k := i+b
  obtain ⟨c,x,t₀,j,l,z,d⟩ := p k (leQ _ _)
  have a := Book.ticket J O d.1.1
  have u := after_root J O a 0
  refine ⟨lo x,Walk.exponent c,Walk.height c,j,llt (leP _ _) u.1,?_,?_⟩
  · rw [scale_eq,draws_eq];exact a.chosen.2.1
  rw [scale_eq]
  have id : cp (lo x) (cp (Walk.exponent c) (cp (Walk.height c) j))=named J (lo x) j :=
    by rw [named,node_id J a.visit]
  rw [id]
  obtain ⟨w,r,_,h,price,credit⟩ := d
  obtain ⟨word,le,v₀⟩ := marks h (Schedule.lanes (plan c (lo x)).s)
  have e := lanes J a.visit
  refine ⟨start J (base J (lo x) l z),word,?_,ll price le,?_,?_⟩
  · have z := llt (leP _ _) (IU823FO.trans u.1 u.2)
    simp only [pos,number] at z
    exact tll z (.inl (by grind))
  · intro i g
    have g' := g
    rw [←e] at g'
    exact ready J v v' y' eq key ac w g' (fun t => credit i g (v₀ i g t))
  intro m u h
  rw [←e]
  exact belongs J O y' key (Slots.entry J O a) u h
end Numeric

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer
