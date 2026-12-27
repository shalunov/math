import R8111Residual

/-! Set-alphabet open reachability and the exact defensive second-mover subtree on a retained stem. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame
open Reachability
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {r : Prop} {B L H R X Y G Q F f g h p s x y z α β : M.obj} {n m k : N M}


/-- The stable table and rank graph do not require Choice. The outside tree
also exists without Choice. The well-ordering is used on the inside branch. -/
theorem set_open_reachability (T : Tree M) (H : M.obj) (h : M.sub H T.nodes)
    (r : Prop) (ac : Brief824.Relative.choice M.toSets) :
    ∃ B F X G, Stable T H r B F X G ∧
      ((M.mem M.empty X ∧ ∃ s, Strategy T r s ∧ Descending T H r X G s ∧
          ∀ p, Path T p → Follows M r s p → ∃ n : N M, M.mem (cut p n) H) ∨
       (¬M.mem M.empty X ∧ ∃ Q, Defense T H r X Q ∧ Challenge.Pruned T Q ∧
          ∀ p, Challenge.Body T Q p → ∀ n : N M, ¬M.mem (cut p n) H)) := by
  obtain ⟨B,F,X,G,d⟩ := attractor T H r
  refine ⟨B,F,X,G,d,?_⟩
  by_cases e : M.mem M.empty X
  · obtain ⟨s,l,t⟩ := d.inside ac e
    exact .inl ⟨e,s,l.legal,l,t⟩
  have q := d.outside h e
  exact .inr ⟨e,_,q,q.pruned,fun p v n a => q.avoids p v ⟨n,a⟩⟩

theorem relative_set_open_reachability (z : Real M) (T : Tree (Packed.relative z))
    (H : (Packed.relative z).obj) (h : (Packed.relative z).sub H T.nodes) (r : Prop) :
    ∃ B F X G, Stable T H r B F X G ∧
      ((∃ s, Strategy T r s ∧ Descending T H r X G s ∧ Reaches T H r s) ∨
       ∃ Q, Defense T H r X Q) := by
  obtain ⟨B,F,X,G,d,⟨_,s,v,l,t⟩|⟨_,Q,q,_⟩⟩ :=
    set_open_reachability T H h r (Packed.origin z).zfc.2
  · exact ⟨B,F,X,G,d,.inl ⟨s,v,l,t⟩⟩
  exact ⟨B,F,X,G,d,.inr ⟨Q,q⟩⟩

/-- The goal on the stem-retaining residual is its intersection with the
original goal. The global side is computed from the stem's own length. -/
theorem residual_open_reachability (d : Challenge.Pruned T R) (a : M.mem f R)
    (H : M.obj) (ac : Brief824.Relative.choice M.toSets) :
    let U := (d.res a).tree
    let r := firstSide (depth T f)
    (∀ i : N M, Turn r (plus (depth T f) i) ↔ Turn True i) ∧
    (∀ i : N M, Turn (¬r) (plus (depth T f) i) ↔ Turn False i) ∧
    ∃ B F X G, Stable U (goals U H) r B F X G ∧
      ((M.mem M.empty X ∧ ∃ s, Strategy U r s ∧ Descending U (goals U H) r X G s ∧
          ∀ p, Challenge.Body T R p → cut p (depth T f) = f → Follows M r s p →
            ∃ n : N M, M.mem (cut p n) H) ∨
       (¬M.mem M.empty X ∧ ∃ Q, Defense U (goals U H) r X Q ∧ Challenge.Second T f R Q ∧
          ∀ p, Challenge.Body T Q p →
            Challenge.Body T R p ∧ cut p (depth T f) = f ∧ ¬Hits M H p)) := by
  let U := (d.res a).tree
  obtain ⟨B,F,X,G,k⟩ := attractor U (goals U H) (firstSide (depth T f))
  refine ⟨Reachability.local_turn _,Reachability.other_turn _,B,F,X,G,k,?_⟩
  by_cases e : M.mem M.empty X
  · obtain ⟨s,l,t⟩ := k.inside ac e
    exact .inl ⟨e,s,l.legal,l,fun _ b w u => residual_hit d a t b w u⟩
  exact .inr ⟨e,residual_outside d a k e⟩

end IU8111DC.TreeGame
