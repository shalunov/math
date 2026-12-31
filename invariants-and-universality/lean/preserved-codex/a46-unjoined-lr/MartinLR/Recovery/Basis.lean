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

open RR.Internal.Joint

/-- Compact basis argument for the existential shifted name. The randomness
test intersects all candidate names. Its cost is bounded by a single member,
which does not enter the test program. -/
theorem random_basis (p : EffectivelyClosed x P) (nonempty : ∃ c, P c)
    (h : MartinLof x m) : ∃ c, P c ∧ MartinLof (join x c) m := by
  obtain ⟨U,d,q,e⟩ := present_closed p
  let G := fun j n r c => ¬stage U 0 n c → stage (test (join x c)) j n r
  let T := fun j n r => ∀ c, G j n r c
  have L (j n r) : Local n (G j n r) := by
    intro a b w g z
    exact (same_stage (join_window (fun _ _ => rfl) w) j r).mp
      (g fun t => z (stageL _ _ _ _ _ w t))
  have gs (j s n) (a : s ≤ n) (r c) (g : G j s r c) : G j n r c :=
    fun z => stage_mono a _ (g fun v => z (stage_mono a _ v))
  have t : Stages x T := by
    refine ⟨fun _ _ _ _ w g c z => stageL _ _ _ _ _ w (g c z),
      fun j s n a r g c => gs j s n a r c (g c),?_⟩
    apply check_all (G:=fun i => G (lo i) (lo (hi i)) (sample (hi (hi i)))) ident.right.left
    · exact fun _ => L _ _ _
    exact impliesPC (q.check d (kon 0) ident.left.right.left ident.right).neg
      (check_universal ((accessSelf x).weave (sampleAccess ident.right))
        (sampleAccess ident.left.right.right) ident.left.left ident.left.right.left)
  obtain ⟨c,u⟩ := nonempty
  have paidT (j n) : stretch (size (T j n) n) (S j) ≤ pow n := by
    have a : Region M (T j n) := by
      intro Γ A r z
      apply allR
      let v := RV.view (V.last A)
      exact (stageD (RV.const _) (Num.const _) (Num.const _) v).neg.imp
        (stageD (testD ((RV.const _).join v)) (Num.const _) (Num.const _) z.up)
    apply ll _ ((FirstJump.Minima.Internal.universal (join x c)).2.1 j n)
    apply stretch_mono
    exact size_mono a (stageR _ _ _) _ fun _ v => v c (fun z => (e _).mp u (stage_open _ z))
  obtain ⟨j,b⟩ := t.pass paidT h
  apply Classical.byContradiction
  intro neg
  have dd : ChoiceDef M (fun n => G j n m) :=
    fun n c => (stageD (RV.const _) (Num.const _) n c).neg.imp
      (stageD (testD ((RV.const _).join c)) (Num.const _) n (RV.const _))
  have all (c) : ∃ n, G j n m c := by
    by_cases v : OpenAt U 0 c
    · obtain ⟨n,w⟩ := (covered ..).mp v
      exact ⟨n,fun u => (u w).elim⟩
    have a := not_not.mp fun e' => neg ⟨c,(e _).mpr v,
      ((FirstJump.Minima.Internal.universal (join x c)).2.2.2 m).mpr e'⟩
    obtain ⟨n,g⟩ := (covered ..).mp (a j)
    exact ⟨n,fun _ => g⟩
  obtain ⟨n,k⟩ := bounded_stage dd (fun n => L j n m) (fun s n a => gs j s n a m) all
  exact b n k

end MartinLR.Recovery
