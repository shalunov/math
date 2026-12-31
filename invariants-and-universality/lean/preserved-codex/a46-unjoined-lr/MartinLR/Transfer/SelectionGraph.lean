import MartinLR.Transfer.FromReport
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 120000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open RR.Internal RR.Internal.Cubical
namespace Reports
variable {x y z r m U X O : Real M} {i j s n t w : N M} {a b c f : Fn M}

open IU8114.Finite
variable {e : N M} {T : Real M} {E : Real M → Prop}

open MartinLR.Hyp Pool Hierarchy
open Visits.Book.Slots.Forecast.Numeric
variable {K : Real M} {G : FirstJump.AttainmentInternal.Graph M}
variable {F : Real M → M.obj} {D d u v A₀ : Real M}

namespace Selection
variable {I H J : Γ → N M} {R S₀ T' U' : Γ → Real M} {W : Γ → Fn M}
variable {h : Full K} {z₀ : Real M} {q : N M} {Y : Real M}

variable {g β : Real M → Real M} {p l : N M}

def Prefix (g : Real M → Real M) := ∀ ⦃x y : Real M⦄ ⦃n : N M⦄, Agree x y n → Agree (g x) (g y) n

def MarkGraph (g : Real M → Real M) (e : N M) (x r y : Real M) :=
  Tree e (g (join x r)) y

theorem inModel (h : Field (fun t => (g t).v)) (e : N M) : InModel (MarkGraph g e) :=
  fun x r y => treeD (Num.const _) (show RV _ (fun _ => g (join _ _)) from h.graph (x.join r)) y

theorem compact (h : Prefix g) (e : N M) : Compact (MarkGraph g e) := by
  rintro x r y n i ⟨t,v,w⟩
  obtain ⟨x',r',y',p,b,c,d⟩ := n (lo t+i)
  have u := h ((Energy.join_agree b c).mono (leP _ _))
  apply p i
  rw [←cyl_eq (d.mono (leQ _ _))]
  exact ⟨t,(Joint.verified_local (u.mono (leP _ _))).mp v,w⟩

def oracle (g : Real M → Real M) (x u r : Real M) := join (g (join x r)) u
def source (g : Real M → Real M) :=
  tape (fun i => bit (g (sample (lo i))) (hi i))

theorem source_read (h : Field (fun t => (g t).v)) (l : Prefix g) (x : Real M) (i : N M) :
    bit (source g) (cp (Cyl x (S i)) i)=bit (g x) i := by
  let j := Num.norm (V.root M)
  have w : Inside (fun i => bit (g (sample (lo i))) (hi i)) :=
    graph_exists (IU821FO.bitD (h.graph (sampleD j.lo)) j.hi)
  rw [source,w.bit_tape,bit_bool,lo_cp,hi_cp]
  exact (l (agreeCyl (sample_mem _)) _ (next _)).symm

structure Reader (d : Real M) (β : Real M → Real M) : Prop where
  respect : Prefix β
  vary : ∀ {Γ : Type u} {A : Ctx M Γ} {R : Γ → Real M},
    RV A R → RV A (fun z => β (R z))
  read : ∀ {a b : Fn M}, Computes (bit d) a → Computes (bit d) b →
    Computes (bit d) (fun i => Cyl (β (sample (a i))) (b i))

theorem selected_bit (h : Field (fun t => (g t).v)) (l : Prefix g)
    (y : TLe (source g) x) (u : Real M)
    (h₁ : Computes (bit (join x u)) a) (h₂ : Computes (bit (join x u)) b) :
    Computes (bit (join x u)) (fun i => bit (oracle g x u (sample (a i))) (b i)) := by
  let q := (compDiv (bit (join x u))).ap h₂
  have w := (y.trans (join_l x u)).ap
    ((Settling.oraclePC (join_l x u) h₁ q.left.succ).pair q.left)
  apply (q.right.ifz w ((join_r x u).ap q.left)).cong
  intro i
  rcases parity (b i) with ⟨j,p|p⟩
  · simp only [p,div_even,lo_cp,hi_cp,ite_true,source_read h l]
    exact (join_spec _ _ _).1.symm
  simp only [p,div_odd,lo_cp,hi_cp,ite_eq_right nz]
  exact (join_spec _ _ _).2.symm

theorem reader (h : Field (fun t => (g t).v)) (l : Prefix g)
    (y : TLe (source g) x) (u : Real M) : Reader (join x u) (oracle g x u) := by
  constructor
  · intro r s n v
    have b := l ((Energy.join_agree (x:=x) (y:=x) (fun _ _ => rfl) v).mono (leP _ _))
    exact (Energy.join_agree b (z:=u) (s:=u) (fun _ _ => rfl)).mono (leP _ _)
  · intro Γ A R r
    have w : RV A (fun i => g (join x (R i))) := h.graph ((RV.const _).join r)
    exact w.join (RV.const _)
  intro a b c d
  exact Computes.tab (r:=fun i => bit (oracle g x u (sample (a i)))) d
    (selected_bit h l y u (c.ap ident.left) ident.right)
end Selection
end Reports
end MartinLR.Transfer
