import Z8111Reuse

/-! The local Zero-side construction for a single fixed announcement. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
open Fixed
universe u
variable {M : Model.{u}} {T : Tree M} {P s h : M.obj} {k : N M}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900

/-- No original letter at the ask index is required to read the announcement
itself. The original history may end precisely at the ask level. -/
theorem fixed_at_ask (c : ClosedPayoff T P) (ac : Brief824.Relative.choice M.toSets)
    (v : Strategy (arena c k) True s) (u : M.mem h T.nodes) (l : ask k ≤ depth T h) :
    ∃ z a Q w f B F X G t W,
      Announcement c k s (cut h (ask k)) z a Q w f ∧ Quasi T P k Q f B F X G t W := by
  obtain ⟨z,a,Q,w,f,d⟩ := announce (closed_challenge T P k c ac) v (T.closed _ u _ l) (dcut u l)
  obtain ⟨B,F,X,G,t,r⟩ := d.control ac
  exact ⟨z,a,Q,w,f,B,F,X,G,t,_,d,d.quasi r⟩

/-- A single announced residual, table, descending selector and internal
quasitree serve every history agreeing through the ask prefix. The next
letter must match to identify the original reply prefix with the stem. -/
theorem fixed_announcement (c : ClosedPayoff T P) (ac : Brief824.Relative.choice M.toSets)
    (v : Strategy (arena c k) True s) (u : M.mem h T.nodes) (l : reply k ≤ depth T h) :
    ∃ z a Q w f B F X G t W,
      FixedOffer c k s h z a Q w f B F X G t W ∧
      (∀ p, Body T W p → ∀ n : N M, reply k ≤ n → M.mem (cut p n) X →
        ¬M.mem p P ∧ ∃ m : N M, n ≤ m ∧ M.mem (cut p m) (missing T P)) := by
  obtain ⟨z,a,Q,w,f,d⟩ := read_prefix (closed_challenge T P k c ac) v u l
  obtain ⟨B,F,X,G,t,W,b⟩ := d.fixed ac
  refine ⟨z,a,Q,w,f,B,F,X,G,t,W,b,?_⟩
  intro p r n e j
  obtain ⟨o,m,i,g,_⟩ := b.guarded.hit p r n (by rwa [d.readback.stem_length]) j
  exact ⟨o,m,i,g⟩

theorem relative_fixed_announcement (p : Real M) {A : Tree (Packed.relative p)}
    {U σ g : (Packed.relative p).obj} {i : N (Packed.relative p)} (c : ClosedPayoff A U)
    (v : Strategy (arena c i) True σ) (u : (Packed.relative p).mem g A.nodes)
    (l : reply i ≤ depth A g) :
    ∃ z a Q w f B F X G t W, FixedOffer c i σ g z a Q w f B F X G t W := by
  obtain ⟨z,a,Q,w,f,B,F,X,G,t,W,b,_⟩ := fixed_announcement c (Packed.origin p).zfc.2 v u l
  exact ⟨z,a,Q,w,f,B,F,X,G,t,W,b⟩

end IU8111DC.TreeGame.Challenge
