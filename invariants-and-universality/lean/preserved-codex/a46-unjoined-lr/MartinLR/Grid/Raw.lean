import MartinLR.Grid.Material
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 280000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

namespace Journal
variable (J : Journal C (join w X) e)

variable {D A₀ T : Real M} {clock b' Q : Fn M} {H' : Catalogue w}

theorem headers (y : C.o = IU823FO.bit Y) : Computes (IU823FO.bit Y) J.header :=
  y ▸ J.headerPC

def observer (H : Catalogue w) (u : TLe (join w X) Y) (a : TLe A₀ Y) (y : C.o = IU823FO.bit Y) :=
  H.observe u a (J.headers y) J.rule

theorem header_values (u : TLe (join w X) Y) (a : TLe A₀ Y) (y : C.o = IU823FO.bit Y)
    (H : Catalogue w) (l : i ≤ J.last k) :
    let O := J.observer H u a y
    let B := J.board k
    let j := B.idAt i
    O.n j = B.len i ∧ O.stop j = J.stopAt k i ∧ O.a j = B.lim ∧
      O.r j = Walk.exponent (nodeAt (B.V i)) := by
  simp only [observer,Catalogue.observe,J.header_at l,label,lo_cp,hi_cp]
  exact ⟨trivial,rfl,trivial,trivial⟩

theorem matchTable (u : TLe (join w X) Y) (a : TLe A₀ Y) (y : C.o = IU823FO.bit Y)
    (H : Catalogue w) (T : Real M) (clock b Q : Fn M) (l : i ≤ J.last k) :
    (J.observer H u a y).Match T ((J.board k).idAt i) (J.stopAt k i) (J.board k).lim
      (H.row X A₀ T clock b Q ((J.board k).len i)) := by
  obtain ⟨n,s,p,_⟩ := J.header_values u a y H l
  refine ⟨n,s,p,?_⟩
  have g := H.reads u a (J.headers y) J.rule T ((J.board k).idAt i)
  change ∀ j, j ≤ (J.observer H u a y).a _ → j ≤ (J.observer H u a y).n _ →
    ∀ l, (J.observer H u a y).n _ ≤ l → l ≤ (J.observer H u a y).stop _ → ∀ b,
      Level ((J.observer H u a y).n _) b → _ at g
  unfold observer at n s p
  simp only [observer,n,s,p] at g
  exact g

theorem raw (u : TLe (join w X) Y) (a : TLe A₀ Y) (y : C.o = IU823FO.bit Y)
    (cfg : Effective C.P w e) (clk : Inside clock) (vb : Inside b') (vq : Inside Q) (den : 0 < q)
    (t : H'.Data X A₀ T D clock b' Q q (J.horizon k)) :
    (J.observer H' u a y).Raw (J.tree H' A₀ T clock b' Q q k) (J.board k).idAt
      (join w X) C.Z D T e (S k) := by
  refine ⟨(J.board k).idPC.1,cfg.exponents k,den,pow_pos _,(J.amountPC k).1,
    fnComp (f:=Catalogue.expense b' Q q) (g:=(J.board k).len) (Catalogue.expenseIn vb vq q) (J.board k).lenPC.1,?_,?_,?_,fun i t => J.right_time t,
    fun i l => ⟨Catalogue.valid t (J.len_pos _ _) (J.small (le_of_lt l)),
      J.matchTable u a y H' T clock b' Q (le_of_lt l)⟩⟩
  · intro Γ A I i
    exact (crossD _ (Num.const _) ((FnV.fixed (J.board k).dPC.1).call i)
      ((FnV.fixed (J.board k).aPC.1).call i).s
      ((FnV.fixed clk).call ((FnV.fixed (J.board k).lenPC.1).call i))).neg
  · change InCyl C.Z (wordAt (J.row k (J.last k)))
    rw [J.last_word]
    exact own _ _
  change rank C.Z ((J.board k).depth (J.last k)) < S ((J.board k).left (J.last k))
  exact ltS.mpr (.inl (J.transcript k).1.2.1.symm)
end Journal
end Schedule.Replay
end MartinLR.Grid
