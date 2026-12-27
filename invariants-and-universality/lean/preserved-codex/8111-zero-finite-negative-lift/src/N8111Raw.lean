import N8111Graph

/-! Projection and carried residual readback at all internal prefixes of the supplied original history. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Negative
universe u
variable {M : Model.{u}}
open Classical Fixed
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H J P Q R U W X a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


theorem Origin.plain_eq (o : Origin c k s z a Q w f m b)
    (u : M.mem h T.nodes) (v : Below T b h) (l : n ≤ depth T h) :
    plain (word T k w b h) n = cut h n := by
  apply (plain_map (o.maps u) (sub_of_le l)).extN
    ((finite_node (T:=T) u).clip (sub_of_le l))
  intro i e
  rw [plain_get _ e,clip_get _ e]
  rcases split_lt i (finish k) with j|j
  · rw [word_before w b (ll o.long v.1) i j,← plain_get _ j,o.answered.raw_view,
      cut_get _ j,prefix_read v (tll j o.long)]
  rw [word_after w b j (tll e l),fst_pair]

theorem Origin.carried_finish (o : Origin c k s z a Q w f m b)
    (v : Below T b h) :
    carried T (word T k w b h) (finish k) = cert T b :=
  (agree_carried (word_before w b (ll o.long v.1)) T (refl _)).trans o.answered.carried_set

theorem Origin.carried_eq (o : Origin c k s z a Q w f m b)
    (u : M.mem h T.nodes) (v : Below T b h) (r : finish k ≤ n) (l : n ≤ depth T h) :
    carried T (word T k w b h) n = residual T (cert T b) (cut h n) := by
  rcases r with r|r
  · subst n
    rw [o.carried_finish v,prefix_cut u v o.long]
    exact (confined (answer_retains o.announced.second.1 o.answered.raw (.inl o.failure)).2.2).symm
  rcases casesN n with rfl|⟨i,rfl⟩
  · exact (lt0 _ r).elim
  rw [carried_s,word_after w b (ltS.mp r) (Sle.mp l),snd_pair]

theorem in_cert (u : M.mem h T.nodes) (v : Below T b h) (l : n ≤ depth T h) :
    M.mem (cut h n) (cert T b) :=
  (mem_res _ _ _ _).mpr ⟨T.closed _ u _ l,linear v (initial u l) u⟩

theorem Origin.state (o : Origin c k s z a Q w f m b)
    (u : M.mem h T.nodes) (v : Below T b h) (r : finish k ≤ n) (l : n ≤ depth T h) :
    Pruned T (carried T (word T k w b h) n) := by
  rw [o.carried_eq u v r l]
  exact ((full_pruned T).res o.found.legal).res (in_cert u v l)

end IU8111DC.TreeGame.Challenge.Negative
