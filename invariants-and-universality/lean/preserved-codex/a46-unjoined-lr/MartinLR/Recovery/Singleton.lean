import MartinLR.Recovery.Projection
import FirstJump.Minima.Internal.Jump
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


/-- Effective uniqueness does not assume a code for the surviving real. -/
theorem singleton_le (p : EffectivelyClosed x P) (v : P m) (u : ∀ r, P r → r = m) :
    TLe m x := by
  obtain ⟨U,d,q,e⟩ := present_closed p
  let G := fun i k j n r => i < n ∧ (¬stage U (j : N M) n r → bit r i = k)
  let T := fun i w => ∀ r, G i (hi w) 0 (lo w) r
  have a : Check (bit x) (fun i => T (lo i) (hi i)) := by
    apply check_all (G:=fun i => G (lo i) (hi (hi i)) 0 (lo (hi i))) ident.right.left
    · intro i r s h l
      exact ⟨l.1,fun v => (h _ l.1).symm.trans
        (l.2 (fun g => v (stageL _ _ _ _ _ h g)))⟩
    exact (Check.lt ident.left.left ident.left.right.left).both
      (impliesPC (checked_stage d q (sampleAccess ident.right) (kon 0)
        ident.left.right.left).neg
        (Check.eq (samplePC ident.right ident.left.left) ident.left.right.right))
  have j (i) : ∃ w, T i w := by
    let B := G i (bit m i) 0
    have dd : ChoiceDef M B := fun n r => ((Num.const _).lt n).and
      ((stageD (RV.const _) (Num.const _) n r).neg.imp
        ((bitD r (Num.const _)).eq (Num.const _)))
    have l (n) : Local n (B n) := fun _ _ h l =>
      ⟨l.1,fun v => (h _ l.1).symm.trans (l.2 (fun g => v (stageL _ _ _ _ _ h g)))⟩
    have g (n t) (s : n ≤ t) (r) (h : B n r) : B t r :=
      ⟨tll h.1 s,fun z => h.2 (fun o => z (stage_mono s _ o))⟩
    have w (r) : ∃ n, B n r := by
      by_cases z : OpenAt U 0 r
      · obtain ⟨n,h⟩ := (covered ..).mp z
        exact ⟨plus (S i) n,tll (next _) (leP ..),fun f => (f (stage_mono (leQ ..) _ h)).elim⟩
      exact ⟨S i,next _,fun _ => by rw [u r ((e _).mpr z)]⟩
    obtain ⟨n,h⟩ := bounded_stage dd l g w
    exact ⟨cp n (bit m i),by unfold T;rw [lo_cp,hi_cp];exact h⟩
  obtain ⟨f,g,h⟩ := choose_check (P:=T) a j
  exact g.right.cong fun i => ((h i m).2 fun t => (e _).mp v (stage_open _ t)).symm

theorem fixed_first (p : EffectivelyClosed x P) (v : P (join m t))
    (u : ∀ r s, P (join r s) → r = m) : TLe m x :=
  singleton_le (project_join p) ⟨t,v⟩ (fun _ ⟨_,h⟩ => u _ _ h)

theorem minimum_first (p : EffectivelyClosed x P) (v : P (join m t))
    (h : MartinLof x (join m t)) (u : ∀ r s, P (join r s) → LexLE m r) :
    FirstJump.Minima.Internal.RandomMinimum x m :=
  ⟨(vanLambalgen.mp h).1,_,project_join p,⟨t,v⟩,fun _ ⟨_,a⟩ => u _ _ a⟩

theorem recover_first (p : EffectivelyClosed x P) (v : P (join m t))
    (h : MartinLof x (join m t)) (u : ∀ r s, P (join r s) → LexLE m r)
    (xy : TLe x y) (q : EffectivelyClosed y Q) (a : Q (join m t))
    (b : ∀ r s, Q (join r s) → r = m) : TLe (IU8114.jump x) y :=
  (minimum_first p v h u).jump_le.trans (join_le xy (fixed_first q a b))

end MartinLR.Recovery
