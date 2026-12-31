import CohenInternal.Selected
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

variable {g : Grid n w} {s₀ z l₀ : N M}

variable {v : N M}

def RateAt (p : Op M) (B : Real M) (Z : M.obj) (n j w h i k : N M) :=
  Rare ((mixSeries h).tickets k) (requestError n h)
    (fun t => (canon (slots k) (pow h)).get t (Cyl (atTime M Z i) k) = 0 ∧
      MixTicketMiss p B n w ((mixSeries h).args j w k t))

theorem rateAtD (p : Op M) (B : Real M) (Z : M.obj) (n j w h : N M) :
    SeqDef M (RateAt p B Z n j w h) := by
  intro Γ C I K i k
  apply rareD (Q:=fun z t => (canon (slots (K z)) (pow h)).get t (Cyl (atTime M Z (I z)) (K z)) = 0 ∧
      MixTicketMiss p B n w ((mixSeries h).args j w (K z) t))
    ((FnV.fixed (mixSeries h).ticketsIn).call k) (Num.const _)
  let t := Num.norm (V.last C)
  let x := Listing.Path.timeD (V.const Z) i.up
  let v := canonD (slotsD k.up) (Num.const (pow h)) t
  apply D.and ((v.look (cylD x k.up)).eq (Num.const _))
  let y := (FnV.fixed (mixSeries h).tableIn).call (k.up.cp t)
  let q := ((Num.const j).cp y).cp (Num.const w)
  apply D.neg;apply D.exR
  let G := RV.view (V.last C.up)
  apply D.and (inCylD G (Num.const _))
  have g := (projectL p ident (kon (look w (S n)))).definition q.up
    (Listing.graphD ((RV.const B).join G))
  simp only [acceptedL_iff] at g
  exact g

theorem common_late (f : SeqDef M F₀)
    (h : ∀ i, i < m → ∃ k₀, ∀ k, k₀ ≤ k → F₀ i k) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∀ i, i < m → F₀ i k := by
  let H := fun i k₀ => ∀ k, k₀ ≤ k → F₀ i k
  have d : SeqDef M H := by
    intro Γ C I J i j
    apply D.allN
    let k := Num.norm (V.last C)
    exact (j.up.le k).imp (f i.up k)
  have v : Inside (fun i => minim (H i)) := graph_exists (minD (P:=fun z => H (asN M z))
    (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
  obtain ⟨n,u⟩ := finite_bound v m
  exact ⟨n,fun k a i b => (min_spec (SeqDef.row d i) (h i b)).1 k (ll (u _ b) a)⟩

end CohenWords.Internal
