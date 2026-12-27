import I8111Prefix

/-! Unconditional play lift for the global player-True level maps, over all announcements simultaneously. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Zero
universe u
variable {M : Model.{u}}
open Classical Phase
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


theorem synchronized (v : Strategy (arena c k) True s) (u : Path T p)
    (e : Responds M True (action T P k L) s p)
    (d : Policy c k s (cut p (reply k)) z a Q w f B F (region T P Q) (rankGraph T P Q)
      (selector T P Q L) L J) :
    Through T k f J p ∧ Obeys (M:=M) True s z (ask k).v := by
  have j := d.setup.offer
  obtain ⟨g,y⟩ := follow_stem v u e j
  refine ⟨⟨u,g,?_⟩,y⟩
  intro i _ r
  rcases split_lt (ask k) i with l|l
  · have eq : cut (cut p i) (ask k) = cut (cut p (reply k)) (ask k) := by
      rw [u.1.cut_cut (down _) (le_of_lt l),u.1.cut_cut (down _) (le_of_lt (earlier k))]
    rw [e i r,late j (by rwa [u.depth_eq]) eq rfl,d.at_node (u.2 i) (by rwa [u.depth_eq])]
    rfl
  have b : i < reply k := ltS.mpr l
  have h := d.stem.2.1 i (by rw [j.readback.stem_length]; exact b) r
  rwa [← g,cut_get _ b,u.1.cut_cut (down _) (le_of_lt b)] at h

theorem global_lift (ac : Brief824.Relative.choice M.toSets) (o : Ordered T L)
    (v : Strategy (arena c k) True s) (u : Path T p)
    (b : Follows M True (whole (arena c k) T True (table (arena c k) T True (action T P k L)) s) p) :
    ∃ y, Lifts c k True s p y := by
  have e := responds (action_causal ac o c k) ac v u b
  obtain ⟨z,a,Q,w,f,j⟩ := Fixed.read_prefix (closed_challenge T P k c ac) v (u.2 (reply k))
    (by rw [u.depth_eq]; exact refl _)
  obtain ⟨B,F,J,d⟩ := uniform_policy o v j
  obtain ⟨t,early⟩ := synchronized v u e d
  obtain ⟨_,_,_,eq⟩ := fixed_lift d.finite t early
  exact ⟨_,eq⟩

end IU8111DC.TreeGame.Challenge.Zero
