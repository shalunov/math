import MartinLR.SamplePiece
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
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal.Listing.Lottery.Shift
open FirstJump.Minima.Internal (evenPart oddPart even_join odd_join)
variable {F : Real M → M.obj} {f P Z₀ : Real M} {β Δ : Real M → Real M} 
open FirstJump.Majorants.Internal (pairPart seedPart pairD seedD pair_join seed_join
  pair_agree seed_agree split_join)

open RR.Internal.Reading FirstJump.Internal.Shifted

/-! A near-full cylinder has unconditioned mass strictly above half
its nominal mass. The precision depends only on the selected cylinder. -/

theorem cover_cylinder (U V : Real M) (w k : N M)
    (q : ∀ r, Agree (sample w) r (lo w) → ¬OpenAt U 0 r → OpenAt V k r) :
    ∃ n, lo w ≤ n ∧ ∀ r, Agree (sample w) r (lo w) → ¬stage U 0 n r → stage V k n r := by
  let P := fun n r => lo w ≤ n ∧ (Agree (sample w) r (lo w) → ¬stage U 0 n r → stage V k n r)
  have a : ChoiceDef M P := fun l t => ((Num.const _).le l).and
    ((agreeD (RV.const _) t (Num.const _)).imp
      ((stageD (RV.const _) (Num.const _) l t).neg.imp (stageD (RV.const _) (Num.const _) l t)))
  have h (n) : Local n (P n) := by
    rintro r s e ⟨z,p⟩
    refine ⟨z,fun v f => stageL _ _ _ _ _ e (p ?_ (fun u => f (stageL _ _ _ _ _ e u)))⟩
    exact fun i l => (v i l).trans (e _ (tll l z)).symm
  have t : ∀ r, ∃ n, P n r := by
    intro r
    by_cases b : OpenAt U 0 r
    · obtain ⟨n,g⟩ := (covered ..).mp b
      exact ⟨plus (lo w) n,leP _ _, fun _ u => (u (stage_mono (leQ _ _) _ g)).elim⟩
    by_cases y : Agree (sample w) r (lo w)
    · obtain ⟨n,g⟩ := (covered ..).mp (q r y b)
      exact ⟨plus (lo w) n,leP _ _,fun _ _ => stage_mono (leQ _ _) _ g⟩
    exact ⟨lo w,refl _,fun p => (y p).elim⟩
  obtain ⟨n,d⟩ := bounded_stage a h (fun _ _ z r u =>
    ⟨ll u.1 z,fun e b => stage_mono z _ (u.2 e fun l => b (stage_mono z _ l))⟩) t
  exact ⟨n,(d (sample w)).1, fun r => (d r).2⟩

theorem density_arith {a b u k : N M} (h : 0 < u) (v : u = plus a b)
    (l : plus (stretch (times (hundred M) b) k) u ≤ stretch u k) : ¬plus a a ≤ u := by
  intro p
  have e := drop_add (show plus a a ≤ plus a b by rwa [←v])
  have hh : plus (1 : N M) 1 ≤ hundred M :=
    sum_mono (Sle.mpr (pow_pos _)) (ll (Sle.mpr (pow_pos _)) (leP _ _))
  have j := left_mono b hh
  rw [times_add,times_one,times_comm b (hundred M)] at j
  have t : u ≤ times (hundred M) b := by rw [v]; exact ll (monoL b e) j
  have u₀ := ll (monoL u (stretch_mono k t)) l
  exact lt0 _ (tll h (drop_add (show plus (stretch u k) u ≤ plus (stretch u k) 0 by
    rw [p0]; exact u₀)))

theorem near_mass {H : Real M → Prop} (u : NearFull H w) : ¬Thin H (S (lo w)) := by
  rintro ⟨V,p,t⟩
  obtain ⟨U,k,a,f⟩ := u
  obtain ⟨n,l,c⟩ := cover_cylinder U V w (S (lo w)) fun r b h => t _ (a r b h)
  have q : Thin (onBlock (Reading.leftIn U n) (sample w) (lo w)) (S (lo w)) :=
    ⟨V,p,fun x d => stage_open _ (c x d.1 d.2)⟩
  have g := clopen_price (blockR (Reading.leftR _ _) _ _) (blockL (Reading.leftL _ _) _ l) q
  have z : amt universeSet (sample w) (lo w) n =
      plus (amt (Reading.leftIn U n) (sample w) (lo w) n)
        (amt (stage U 0 n) (sample w) (lo w) n) := by
    apply size_add (blockR (Reading.leftR _ _) _ _) (blockR (stageR _ _ _) _ _)
      (blockL (Reading.leftL _ _) _ l)
    · exact fun _ e h => e.2 h.2
    exact fun x => ⟨fun h => (em (stage U 0 n x)).symm.imp
      (fun e => ⟨h.1,e⟩) (fun e => ⟨h.1,e⟩),
      fun j => ⟨j.elim And.left And.left,trivial⟩⟩
  obtain ⟨r,rfl⟩ := apart l
  have eq := conditioned_count w r (univR M)
  have e : amt universeSet (sample w) (lo w) (plus (lo w) r) = pow r := eq.trans (whole r)
  apply density_arith (e.symm ▸ pow_pos r) z (f _ l)
  apply cancel_stretch (n:=lo w)
  rw [stretch_add,e,pow,← stretch_assoc,comm r (lo w)]
  rw [stretch_s] at g
  exact g

end MartinLR
