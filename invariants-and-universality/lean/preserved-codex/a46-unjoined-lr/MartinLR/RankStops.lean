import MartinLR.SelectRank

/-! First return times and unconditional prefix stability on each
stopped cell. No clock is selected externally. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Cofinal AboveJump cone_cofinal)
open FirstJump.Minima.Internal (LexLE RandomMinimum EffectivelyClosed uniform_of_le vanLambalgen)
noncomputable section
namespace MartinLR
open Classical Computes Hyp
universe u
variable {M : Model.{u}} {x a m o K B : Real M} {P : Real M → Prop} {F : Real M → M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {y z t r A : Real M} {Γ : Type u} {C : Ctx M Γ} {X Y : Γ → Real M}
open FirstJump.Minima.Internal (evenPart oddPart even_join odd_join)
open FirstJump.Internal.Shifted (AE Regular Names present ShiftEq AdjoinsAE NearFull)
open RR.Internal.Chart RR.Internal.Consumer
variable {b s v : Real M} {i j n w : N M}
open FirstJump.Internal.Shifted (Adjoins fair_adjoining joined_shift regular_ae joined_presentations
  presentD presentVarD regularD random_adjoin ae_swap BiRegion)
open Weighted (Ranked FiniteCost)
open FirstJump.Internal.Shifted (regularVarD nearFullD DefCollection Selected InCollection select_degree)
variable {Z U T L R : Γ → Real M} {I : Γ → N M} {G : Γ → Fn M}
open Recovery (Stop exists_stop stopped_cell disjoint_stops)

theorem RankRun.stop {g : Fn M} (h : RankRun b B m t v i s r g) (n : N M) :
    ∃ l, Stop v (lo i) n l s ∧ n ≤ l ∧
      (∀ k, Stop v (lo i) n k s → l = k) ∧
      ∀ z, Agree s z l → Stop v (lo i) n l z ∧
        ∀ a f, RankRun b B m t v i z a f → Cyl r n = Cyl a n := by
  obtain ⟨l,u⟩ := exists_stop h.1 (n:=n) ⟨r,rfl⟩
  refine ⟨l,u,u.1.1,fun k p => disjoint_stops u p (fun _ _ => rfl),?_⟩
  intro z e
  exact ⟨Recovery.stop_local _ _ _ _ s z e u,fun a f y => (stopped_cell h.1 u e y.1).2.2⟩

theorem RankRun.unique {g h : Fn M} (q : RankRun b B m t v i s r g)
    (u : RankRun b B m t v i s a h) : r = a ∧ g = h := by
  constructor
  · apply Real.by_bit
    intro n
    have y : Cyl r (S n) = Cyl a (S n) := (q.1 _ _).mp ((u.1 _ _).mpr rfl)
    exact agreeCyl (show InCyl a (Cyl r (S n)) from y.symm ▸ own a (S n)) n (next n)
  funext n
  exact (q.2.2.1 n _).mp ((u.2.2.1 n _).mpr rfl)

theorem RankRow.read {g : Fn M} (u : RankRun b B m t v i s r g) :
    TLe r (join v s) ∧ Computes (bit (join (present b B s) m)) g := by
  have aux {X : Real M} {d : N M} {f : Fn M} (c : Finite.Implements X d f) :
      Computes (bit X) f := by
    let P := fun j w => Finite.Verified X (hi w) ∧ Finite.Row (hi w) d j (lo w)
    have q : Check (bit X) (fun z => P (lo z) (hi z)) :=
      (Finite.verifiedPC X ident.right.right).both
        (Finite.rowPC ident.right.right (kon d) ident.left ident.right.left)
    obtain ⟨a,p,w⟩ := choose_check (P:=P) q (by
      intro j
      obtain ⟨y,l,z⟩ := (c j _).mpr rfl
      exact ⟨cp (f j) y,by simp only [P,lo_cp,hi_cp];exact ⟨l,z⟩⟩)
    exact p.left.cong fun j => ((c j _).mp ⟨_,w j⟩).symm
  refine ⟨?_,aux u.2.2.1⟩
  exact ((aux u.1).ap ident.succ).look ident |>.cong fun n => look_tab (bitIn r) (next n)

end MartinLR
