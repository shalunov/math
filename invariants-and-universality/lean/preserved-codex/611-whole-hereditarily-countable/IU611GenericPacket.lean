import IU611GenericClause

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

variable {a' : N.obj → Prop}

theorem treeProof (tree : SyntaxTree M d t l f n) {P : M.obj → Prop}
    (dp : L.D (Context.base M) P)
    (step : ∀ s, M.mem s t → (∀ i, M.mem i t → Child M d s i → P i) → P s) :
    ∀ s, M.mem s t → P s := by
  intro s hs
  apply Classical.byContradiction
  intro ne
  obtain ⟨b,e⟩ := separate t (P:=fun i => ¬ P i) (by repeat' first | exact dp | foStep)
  obtain ⟨i,hi,m⟩ := tree.2.2.2.2.1 b (fun _ h => ((e _).mp h).1)
    (fun k => z.empty_spec _ (k ▸ (e _).mpr ⟨hs,ne⟩))
  have q := (e _).mp hi
  exact q.2 (step _ q.1 (fun _ a c => Classical.byContradiction fun z =>
    m _ ((e _).mpr ⟨a,z⟩) c))

theorem genericTruth (m : Meets N G a') (a : Traceable J G a')
    (r : Records J G a' x y) (zip : Zip M x y w) (tree : SyntaxTree N D T L' F H)
    (out : SyntaxTree M (J.up D) (J.up T) (J.up L') (J.up F) (J.up H))
    (tab : Table N D T L' F H G T V)
    (ev : Evaluation M (J.up D) (J.up T) (J.up L') (J.up F) (J.up H) w v)
    (hs : N.mem S T) : Hit N G a' (N.atPair V S) ↔ M.mem (J.up S) v := by
  obtain ⟨b,bh⟩ := a
  let P := fun s => Traced M (J.up G) b (J.up V) s ↔ M.mem s v
  have h : ∀ s, M.mem s (J.up T) → P s := by
    refine treeProof out (P:=P) (by unfold P Traced;repeat' foStep) ?_
    intro s e ih
    obtain ⟨i,it,rfl⟩ := (J.members _ _).mp e
    unfold P
    rw [←traceHit bh]
    apply valueTransfer m r zip tree tab ev it
    intro j jt c
    rw [traceHit bh]
    exact ih _ (J.mem.mpr jt) (childIff.mpr c)
  exact (traceHit bh _).trans (h _ (J.mem.mpr hs))

theorem packetTruth (m : Meets N G a') (a : Traceable J G a')
    (r : Records J G a' x y) (hc : Cantor M c) (hx : M.mem x c) (hy : M.mem y c)
    (code : ReadsGraph M c g u (J.up D) (J.up T) (J.up L') (J.up F) (J.up H))
    (tree : SyntaxTree N D T L' F H) (tab : Table N D T L' F H G T V) :
    Hit N G a' (N.atPair V N.empty) ↔ M.atPair g x y := by
  obtain ⟨w,zip⟩ := zipExists ((hc _).mp hx) ((hc _).mp hy)
  obtain ⟨_,ev⟩ := evaluationExists code.2.2 w
  have h := genericTruth m a r zip tree code.2.2 tab ev tree.2.1
  rw [J.empty] at h
  exact h.trans (code.correct hx hy zip ev)

theorem packetName (code : ReadsGraph M c r u d t l f n) (hc : Cantor M c)
    (ha : M.isTrans a) (hu : Inner M a u) {C R : (model ha).obj}
    (k : Restricts (inc ha) c r C R) (G : (model ha).obj) :
    let N := model ha
    let J := inc ha
    ∃ V : N.obj, ∀ A : N.obj → Prop, Meets N G A → Traceable J G A →
      ∀ x y, M.mem x c → M.mem y c → Records J G A x y →
        (Hit N G A (N.atPair V N.empty) ↔ M.atPair r x y) := by
  haveI : ZF (model ha) := modelZF ha
  obtain ⟨D,T,L,F,H,w,ed,et,el,ef,en⟩ := code.restrict ha hu k
  obtain ⟨V,h⟩ := tableExists w.2.2 G
  rw [←ed,←et,←el,←ef,←en] at code
  exact ⟨V,fun _ m b _ _ hx hy recd => packetTruth m b recd hc hx hy code w.2.2 h⟩

end IU611.Fusion
