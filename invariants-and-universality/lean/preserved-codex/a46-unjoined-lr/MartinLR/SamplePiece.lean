import MartinLR.IndexedRun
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
open Weighted RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal.Listing.Lottery.Shift
open FirstJump.Minima.Internal (evenPart oddPart even_join odd_join)
variable {F : Real M → M.obj} {f P Z₀ : Real M} {β Δ : Real M → Real M} {J₀ : Catalog x}
open FirstJump.Majorants.Internal (pairPart seedPart pairD seedD pair_join seed_join
  pair_agree seed_agree split_join)


/-! This construction fixes the sample piece before choosing any of the
clopen dyadic weights. There is no assertion of approximation here. -/

theorem indexed_piece (a : Field (fun r => (β r).v)) (c : Field (fun r => (Δ r).v))
    (o : OpenChart β Δ) (h : ∀ r, ¬OpenAt P 0 r → IndexedRun β Δ x f m j i r)
    (d : J₀.count = orderLimit) :
    Piece P x f J₀ (lo i) (hi i) (orderProcess β Δ m j) := by
  refine ⟨orderProcessD a c m j,?_,?_⟩
  · intro n r z
    obtain ⟨l,y,u,_,_,v,w,_⟩ := h r z
    exact order_near o ((emits_iff (o.1 _) l v).mpr ⟨w n,rfl⟩)
  intro r z
  obtain ⟨l,y,u,A,R,v,w,T⟩ := h r z
  have q (n : N M) : orderProcess β Δ m j n r = normalizeOrder n (val M u n) :=
    read_order ((emits_iff (o.1 _) l v).mpr ⟨w n,rfl⟩)
  refine ⟨y,A,R,cost_congr ?_ T,?_⟩
  · intro n b e
    unfold atTape
    rw [q n]; exact normalize_look _ e
  intro n
  rw [q n,d]
  have g := normalize_letter (w n)
  exact ⟨g.bound,g.1⟩

theorem order_piece (ad : AD M) (a : Field (fun r => (β r).v))
    (c : Field (fun r => (Δ r).v)) (o : OpenChart β Δ)
    (p : RR.Internal.Positive (fun r => ∃ i, IndexedRun β Δ x f m j i r)) :
    ∃ P e C l, ¬Thin (fun r => ¬OpenAt P 0 r) l ∧
      ∀ J : Catalog x, J.count = orderLimit → Piece P x f J e C (orderProcess β Δ m j) := by
  obtain ⟨i,P,l,d,t⟩ := fixed_closed ad (indexedD a c x f m j) p
  exact ⟨P,lo i,hi i,l,d,fun _ => indexed_piece a c o t⟩

end MartinLR
