import MartinLR.Grid.Within
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 370000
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

/-- Every actual root has one simultaneous finite stage at which all its
leaves, including the unique terminal, have already been entered. -/
theorem replay (cfg : Effective C.P w e) (eq : C.g = lists C.P.descriptions X) (k : N M) :
    ∃ s, ∀ j, j ≤ J.last k →
      Reader.read C.P.reader X k s (J.choices k) j =
        cp 1 (cp (J.board k).baseDepth (cp (wordAt (J.row k j))
          (cp ((J.board k).len j) (S ((J.board k).left j))))) := by
  obtain ⟨s,a,b,h,v⟩ := J.pass k
  have pass : C.P.Pass (C.P.answers X s) (C.P.supports X s) (J.choices k) k (J.last k) s := by
    refine ⟨a,b,h,fun i t => ?_⟩
    have g := v i t
    exact Copies.good C.active (cfg.ready _) g (J.issued cfg eq s _ g.1) (refl _)
  refine ⟨s,fun j l => ?_⟩
  have d := v j (ltS.mpr l)
  have z := (J.issued cfg eq s _ d.1).answer_same C.active (cfg.ready _) d.2.2.1
  rw [answerEq ((present _ _ _ _ _ _).mpr (pass.shorter l)),←z]
  simp only [Engine.answer,J.points (refl k),J.history _ k (fun _ => J.choices_at) (refl _)]
  rfl

theorem start_grade (i) : lo (J.states i) ≤ (J.board i).idAt (J.last i) :=
  (J.transcript i).1.1.2.2.2.2.1
theorem ends_grade (i) : (J.board i).idAt (J.last i) < lo (J.states (S i)) := by
  rw [J.next,finish,lo_cp]
  exact (J.transcript i).2.2.2.2

theorem increments (k) : S k ≤ lo (J.states k) := by
  apply D.ind (r:=fun k => S k ≤ lo (J.states k)) _ _ _ k
  · let i := Num.norm (V.root M)
    exact i.s.le ((FnV.fixed J.statesPC.1).call i).lo
  · rw [states,series_zero J.compiled C.active.power,Walk.origin,lo_cp]
    exact refl _
  intro k ih
  exact Sle.mpr (llt (ll ih (J.start_grade k)) (J.ends_grade k))

theorem id_order (l : i ≤ J.last k) (q : j ≤ J.last m) (u : k < m) :
    (J.board k).idAt i < (J.board m).idAt j := by
  have v : (J.board k).idAt i ≤ (J.board k).idAt (J.last k) := by
    rcases l with rfl|h
    · exact refl _
    exact le_of_lt (((J.transcript k).1.1.2.2.2.2.2 _ h).2.2)
  have w : lo (J.states (S k)) ≤ lo (J.states m) :=
    Cut.growing (f:=fun i => lo (J.states i)) J.statesPC.left.1
      (fun i _ => le_of_lt (llt (J.start_grade i) (J.ends_grade i))) (refl _) (Sle.mpr u)
  exact tll (llt v (J.ends_grade k)) (ll w (J.known q).2.2.2.2.1)
end Journal

/-- Instantiate both evaluators with the very same dispatch, exponent,
crossing index and full-support program. -/
theorem actual (h : Full K) (a : TLe K w) (c : TLe (Cut.table K) w)
    (u : TLe (join w X) Y) (z : TLe Z Y)
    (cut : ∀ d i, (∃ s, First (join w X) e d i s) ↔ i ≤ rank Z d)
    (v : Computes (IU823FO.bit w) g) :
    ∃ (C : Course M) (_J : Journal C (join w X) e), C.K = K ∧ C.Z = Z ∧
      C.o = IU823FO.bit Y ∧ C.P.descriptions = g ∧ Effective C.P w e ∧
      C.g = lists C.P.descriptions X := by
  obtain ⟨P,δ,s,cfg,dec,tu,_⟩ := build h a c v e
  obtain ⟨f,q,b⟩ := lookup u z cut
  have y : Computes (IU823FO.bit Y) (IU823FO.bit w) := (join_l w X).trans u
  have l : Computes (IU823FO.bit Y) (IU823FO.bit (join w X)) := u
  have mg := l.trans (lists_comp cfg.table X)
  have eff := Walk.ready a y z dec (leafPC q mg)
  obtain ⟨F,fc,t⟩ := Ops.compiler h eff tu.dispatch
  let D : Course M := ⟨P,K,Z,δ,f,lists P.descriptions X,IU823FO.bit Y,h,tu,
    ⟨y.trans cfg.go,y.trans cfg.stop,y.trans cfg.power,q,mg⟩,
    (tickPC dec (reservePC a) 1).1,(tickPC dec (reservePC a) 0).1,eff⟩
  exact ⟨D,⟨F,fc,b,z,t⟩,rfl,rfl,rfl,s,cfg,rfl⟩
end Schedule.Replay
end MartinLR.Grid
