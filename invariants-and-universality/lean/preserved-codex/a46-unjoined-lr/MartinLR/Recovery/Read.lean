import MartinLR.Recovery.Projection
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}


theorem compact_checks {G : N M → Real M → Prop}
    (u : Computes (bit x) a) (l : ∀ i, Local (a i) (G i))
    (p : Check (bit x) (fun i => G (hi i) (sample (lo i)))) :
    EffectivelyClosed x (fun r => ∀ i, G i r) := by
  let T := fun w i => a i ≤ lo w → G i (sample w)
  have t : Check (bit x) (fun w => ∀ i, i < lo w → T w i) :=
    checkEvery (T:=T) (impliesPC (Check.le (u.ap ident.right) ident.left.left) p) ident.left
  refine ec_closedCode.mpr ⟨_,t,fun r => ⟨?_,?_⟩⟩
  · intro h n i _ e
    rw [Cyl,lo_tab] at e
    exact l i _ _ ((agreeCyl (sample_mem (Cyl r n))).mono e) (h i)
  intro h i
  let n := plus (S i) (a i)
  have g := h n i
  unfold T at g
  rw [Cyl,lo_tab] at g
  exact l i (sample (Cyl r n)) r
    (fun j v => (agreeCyl (sample_mem _) j (tll v (leQ ..))).symm)
    (g (tll (next _) (leP ..)) (leQ ..))

/-- Bit program with an effective modulus, both over the same oracle. -/
structure Reader (x : Real M) (g : Real M → Real M) : Prop where
  scans : ∀ {R}, Accessible (bit x) R → Accessible (bit x) (fun i => g (R i))
  window : ∃ a, Computes (bit x) a ∧ ∀ i r s, Agree r s (a i) → Agree (g r) (g s) i

variable {g h : Real M → Real M}

theorem Reader.self (x : Real M) : Reader x id :=
  ⟨fun p => p,_,ident,fun _ _ _ v => v⟩

theorem Reader.fixed (d : TLe m x) : Reader x (fun _ => m) :=
  ⟨fun _ => Computes.ap d ident.right,_,kon 0,fun _ _ _ _ _ _ => rfl⟩

theorem Reader.even (u : Reader x g) : Reader x (fun r => evenPart (g r)) := by
  obtain ⟨a,d,q⟩ := u.window
  exact ⟨fun p => (u.scans p).even,_,d.ap (ident.add ident),
    fun _ _ _ h => (split_agree (q _ _ _ h)).1⟩

theorem Reader.odd (u : Reader x g) : Reader x (fun r => oddPart (g r)) := by
  obtain ⟨a,d,q⟩ := u.window
  exact ⟨fun p => (u.scans p).odd,_,d.ap (ident.add ident),
    fun _ _ _ h => (split_agree (q _ _ _ h)).2⟩

theorem Reader.weave (u : Reader x g) (v : Reader x h) :
    Reader x (fun r => join (g r) (h r)) := by
  obtain ⟨a,d,q⟩ := u.window
  obtain ⟨b,e,w⟩ := v.window
  exact ⟨fun p => (u.scans p).weave (v.scans p),_,d.add e,fun _ _ _ l =>
    join_window (q _ _ _ (l.mono (leP ..))) (w _ _ _ (l.mono (leQ ..)))⟩

theorem Reader.pull (u : Reader x g) (p : EffectivelyClosed x P) :
    EffectivelyClosed x (fun r => P (g r)) := by
  obtain ⟨U,d,t,e⟩ := present_closed p
  obtain ⟨a,q,s⟩ := u.window
  have v := compact_checks (G:=fun n r => ¬stage U 0 n (g r)) q
    (fun n r y h z l => z (stageL _ _ _ _ _
      (s n y r (fun i v => (h i v).symm)) l))
    (checked_stage d t (u.scans (sampleAccess ident.left)) (kon 0) ident.right).neg
  have l : (fun r => P (g r)) = fun r => ∀ n, ¬stage U 0 n (g r) := by
    funext r
    exact propext ((e _).trans ((not_congr (covered ..)).trans not_exists))
  rw [l]
  exact v

open RR.Internal.Joint
def Outside (x r : Real M) := ¬OpenAt (test x) 0 r

theorem Outside.random (p : Outside x r) : MartinLof x r :=
  ((FirstJump.Minima.Internal.universal x).2.2.2 r).mpr fun a => p (a 0)

theorem Reader.avoid (u : Reader x g) (v : Reader x h) :
    EffectivelyClosed x (fun r => Outside (g r) (h r)) := by
  obtain ⟨a,d,q⟩ := u.window
  obtain ⟨b,e,w⟩ := v.window
  have l : (fun r => Outside (g r) (h r)) =
      (fun r => ∀ n, ¬stage (test (g r)) 0 n (h r)) := by
    funext r
    exact propext ((not_congr (covered ..)).trans not_exists)
  rw [l]
  apply compact_checks (d.add e)
  · intro i r s z p f
    exact p ((same_stage (q i r s (z.mono (leP ..))) _ _).mpr (stageL _ _ _ _ _
      (fun j k => (w _ _ _ (z.mono (leQ ..)) j k).symm) f))
  exact (check_universal (u.scans (sampleAccess ident.left)) (v.scans (sampleAccess ident.left))
    (kon 0) ident.right).neg

end MartinLR.Recovery
