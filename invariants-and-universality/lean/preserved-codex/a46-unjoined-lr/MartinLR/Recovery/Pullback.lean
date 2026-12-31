import MartinLR.Recovery.Graph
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

open RR.Internal.Joint RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
variable {H : Real M → Prop} {R : Real M → Real M → Prop}

/-- The graph is coded as output joined to input. For triangular moves
the required bound is a finite dyadic loss on *clopen* inputs. -/
def VolumeBound (H : Real M → Prop) (k : N M) :=
  ∀ j n (P : Real M → Prop), Region M P → Local n P → Thin P (plus k j) →
    Thin (fun r => ∀ z, H (join r z) → P z) j

theorem random_preimage (d : EffectivelyClosed x H) (u : VolumeBound H k)
    (h : MartinLof x m) : ∃ z, H (join m z) ∧ MartinLof x z := by
  obtain ⟨U,l,p,e⟩ := present_closed d
  let G := fun j n r z => ¬stage U 0 n (join r z) → stage (test x) (plus k j) n z
  let T := fun j n r => ∀ z, G j n r z
  have L (j n r) : Local n (G j n r) := fun _ _ a v w =>
    stageL _ _ _ _ _ a (v fun b => w (stageL _ _ _ _ _ (join_window (fun _ _ => rfl) a) b))
  have g (j s n) (a : s ≤ n) (r z) (v : G j s r z) : G j n r z :=
    fun t => stage_mono a _ (v fun w => t (stage_mono a _ w))
  have t : Stages x T := by
    refine ⟨?_,fun j s n a r v z => g j s n a r z (v z),?_⟩
    · intro j n r y w v z a
      exact v z fun b => a (stageL _ _ _ _ _ (join_window w (fun _ _ => rfl)) b)
    apply check_all (G:=fun i => G (lo i) (lo (hi i)) (sample (hi (hi i)))) ident.right.left
    · exact fun _ => L _ _ _
    exact impliesPC (checked_stage l p
      ((sampleAccess ident.left.right.right).weave (sampleAccess ident.right))
      (kon 0) ident.left.right.left).neg (check_universal (accessSelf x)
      (sampleAccess ident.right) ((kon k).add ident.left.left) ident.left.right.left)
  have paidT (j n) : stretch (size (T j n) n) (S j) ≤ pow n := by
    have a : Region M (T j n) := by
      intro Γ A r z
      apply allR
      let v := RV.view (V.last A)
      exact (stageD (RV.const _) (Num.const _) (Num.const _) (z.up.join v)).neg.imp
        (stageD (RV.const _) (Num.const _) (Num.const _) v)
    have b := (FirstJump.Minima.Internal.universal x).2.1 (plus k j) n
    have w := clopen_thin (stageR _ _ _) (stageL _ _ _) b
    rw [←ps] at w
    exact clopen_price a (t.localAt j n) ((u _ n _ (stageR _ _ _) (stageL _ _ _) w).sub
      fun _ v _ h => v _ (fun g => (e _).mp h (stage_open _ g)))
  obtain ⟨j,b⟩ := t.pass paidT h
  apply Classical.byContradiction
  intro neg
  have dd : ChoiceDef M (fun n => G j n m) := fun n z =>
    (stageD (RV.const _) (Num.const _) n ((RV.const _).join z)).neg.imp
      (stageD (RV.const _) (Num.const _) n z)
  have all (z) : ∃ n, G j n m z := by
    by_cases v : OpenAt U 0 (join m z)
    · obtain ⟨n,w⟩ := (covered ..).mp v
      exact ⟨n,fun u => (u w).elim⟩
    have a := not_not.mp fun q => neg ⟨z,(e _).mpr v,
      ((FirstJump.Minima.Internal.universal x).2.2.2 z).mpr q⟩
    obtain ⟨n,g⟩ := (covered ..).mp (a (plus k j))
    exact ⟨n,fun _ => g⟩
  obtain ⟨n,q⟩ := bounded_stage dd (fun n => L j n m) (fun s n a => g j s n a m) all
  exact b n q

def Back (H P : Real M → Prop) (z : Real M) :=
  ∃ m, H (join m z) ∧ P m

theorem back_closed (d : EffectivelyClosed x H) (p : EffectivelyClosed x P) :
    EffectivelyClosed x (Back H P) := by
  let a := Reader.self x
  have v := project_join (ec_inter ((a.odd.weave a.even).pull d) (a.odd.pull p))
  simp only [id,even_join,odd_join] at v
  exact v

/-- Order reflection only against random reference points is used. -/
def Reflects (R : Real M → Real M → Prop) (x : Real M) (H : Real M → Prop) :=
  ∀ m z r s, MartinLof x m → MartinLof x z →
    H (join m z) → H (join r s) → R m r → R z s

theorem pull_minimum (d : EffectivelyClosed x H) (u : VolumeBound H k)
    (r : Reflects R x H) (h : MartinLof x m) (l : Least R P m) :
    ∃ z, H (join m z) ∧ MartinLof x z ∧ Least R (Back H P) z := by
  obtain ⟨z,a,v⟩ := random_preimage d u h
  exact ⟨z,a,v,⟨m,a,l.1⟩,fun _ ⟨s,b,q⟩ => r _ _ _ _ h v a b (l.2 s q)⟩

end MartinLR.Recovery
