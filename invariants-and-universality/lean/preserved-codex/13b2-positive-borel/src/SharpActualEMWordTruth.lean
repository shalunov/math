import SharpActualEMWordCollapse
import SharpActualEMValidator
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B γ σ τ i j a W U g Fixed Key Words Z α Y L R O T : V.obj}
  {J : V.obj → Prop} {G : SharpEMDecoder V}

/-- Ordinary readings at all increasing reselections of the moving
addresses in the tail. Zero and one continue to name B and γ. -/
def sharpEMWordTruth (V : ZFCModel.{0}) (B γ : V.obj) (J : V.obj → Prop)
    (j g Fixed Key Words R : V.obj) : Prop :=
  ∀ p : Formula, ∃ c, ∀ m Z' α' Y',
    SharpEMMount V V.omega m γ B Fixed Key Words Z' α' Y' →
    (∀ n, V.mem n (sharpTag V 2) → V.app m n = V.app g n) →
    (∀ n, V.mem n V.omega → ¬ V.mem n (sharpTag V 2) →
      J (V.app m n) ∧ ¬ V.mem (V.app m n) j) →
    (∀ n l, V.mem n V.omega → V.mem l V.omega → ¬ V.mem n (sharpTag V 2) →
      V.mem n l → V.mem (V.app m n) (V.app m l)) →
    ∀ w, V.mem w Words →
      (V.atPair R c w ↔ sharpClassSat V.mem (sharpLiteralConstructible V B)
        (sharpExternalEnv V (V.app α' w)) p)

theorem sharp_actual_em_word_truth
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) γ) (jj : J j)
    (cut : imageCut V (sharpLiteralConstructible V B) (fun z => z = B) a U)
    (h : sharpEMWordRows V B γ σ τ L R i a W U g Fixed Key Words Z α Y)
    (moving : ∀ n, V.mem n V.omega → ¬ V.mem n (sharpTag V 2) →
      J (V.app g n) ∧ ¬ V.mem (V.app g n) j) :
    sharpEMWordTruth V B γ J j g Fixed Key Words R := by
  obtain ⟨pair,_,_,_,zu,⟨_,m⟩,_,C,E,S,frame,_,diag⟩ := h
  obtain ⟨_,_,_,_,assn,_⟩ := pair.2.2.2.2
  intro p
  obtain ⟨c,code⟩ := sharp_actual_em_uniform_ordinary_row V 0 p
  obtain ⟨cc,read⟩ := code _ _ _ _ _ frame
  refine ⟨c,fun _ _ _ _ mount eq mv inc w ww => ?_⟩
  have am := sharp_em_map_widen ((m.full _).mpr ⟨w,ww,rfl⟩) zu
  have inside (n : Nat) : V.mem (sharpExternalEnv V (V.app α w) n) U :=
    (am.2 _ (emCompiler_sharp_tag_natural V n)).1
  exact (diag.2 c w cc ww).trans ((read _ am).trans ((cut.2.2.2.2 _ inside p).trans
    (sharp_actual_em_word_sequence tail jj assn moving m mount eq mv inc w ww p)))

/-- Actual internal semantics of every word of the given diagram on
the named transitive collapse, including the nonstandard rooted codes. -/
theorem sharp_actual_em_word_collapse_read
    (m : SharpEMMount V V.omega g γ B Fixed Key Words Z α Y)
    (h : sharpEMWordCollapse G B γ U O Z Words α R T) :
    ∃ H F E D I S Rows X Stock M,
      V.sub Z H ∧ V.Map F H T ∧ V.Onto F H T ∧ V.InjOn F H ∧ V.isTrans T ∧
      V.app F B = B ∧ V.app F γ = γ ∧ (∀ x, V.mem x γ → V.app F x = x) ∧
      SharpEMReads G T B E D I S Rows X ∧ V.Map M Stock E ∧
      ∀ w, V.mem w Words → V.Map (V.app M (V.app α w)) V.omega T ∧
        sharpEMRelated V F (V.app α w) (V.app M (V.app α w)) ∧
        ∀ c, V.mem c G.C → (V.atPair R c w ↔ V.atPair S c (V.app M (V.app α w))) := by
  obtain ⟨_,_,_,_,_,_,_,H,_,_,F,E,D,I,S,Rows,X,Stock,M,q,_,diag,_⟩ := h
  refine ⟨H,F,E,D,I,S,Rows,X,Stock,M,q.hull.seed,q.map,q.onto,q.inj,q.trans,q.mark,q.bound,
    q.fixed,q.new,q.transport,fun w ww => ?_⟩
  have wm := (q.stock _).mpr (sharp_em_map_widen ((m.full _).mpr ⟨w,ww,rfl⟩) q.hull.seed)
  exact ⟨(q.new.env _).mp (q.transport.2 _ wm).1,q.slots _ wm,fun c cc => diag.2 _ _ cc ww⟩

theorem sharp_actual_em_canonical_candidate (og : V.Ordinal γ) (bg : V.sub B γ)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) γ) :
    ∃ σ τ L R j i a W U g Fixed Key Words Z α Y, J j ∧ J i ∧ J a ∧ V.mem j i ∧
      imageCut V (sharpLiteralConstructible V B) (fun z => z = B) a U ∧
      sharpEMWordRows V B γ σ τ L R i a W U g Fixed Key Words Z α Y ∧
      sharpEMWordTruth V B γ J j g Fixed Key Words R ∧
      (∀ r, sharpEMWordPoint V B (sharpEMWordWitness V γ σ τ L R) r →
        V.Ordinal r ∧ V.mem γ r ∧ ¬ ∃ z, V.mem z r ∧ r = V.succ z) ∧
      longBlocks V (sharpEMWordPoint V B (sharpEMWordWitness V γ σ τ L R)) ∧
      ∀ G : SharpEMDecoder V, ∃ O O' T T', sharpEMCanonicalAt V B a W O ∧
        V.isTrans T ∧ V.mem B T ∧ V.mem γ T ∧ V.isTrans T' ∧ V.mem B T' ∧ V.mem γ T' ∧
        sharpEMWordCollapse G B γ W O Z Words α L T ∧
        sharpEMWordCollapse G B γ U O' Z Words α R T' ∧
        sharpEMCanonicalModel G a W B O γ V.omega g T L ∧
        ∀ x y, V.mem x W → V.mem y W → V.mem x U → V.mem y U → (V.atPair O x y ↔ V.atPair O' x y) := by
  obtain ⟨σ,τ,L,R,j,i,a,W,U,g,Fixed,Key,Words,Z,α,Y,jj,ji,ja,ji',cut,h,mov,lim,blocks⟩ :=
    sharp_actual_em_cofinal_word_rows og bg tail
  exact ⟨σ,τ,L,R,j,i,a,W,U,g,Fixed,Key,Words,Z,α,Y,jj,ji,ja,ji',cut,h,
    sharp_actual_em_word_truth tail jj cut h mov,fun _ p => lim _ (sharp_actual_em_word_point_left p),
    blocks,fun G => sharp_actual_em_word_models G h⟩
end IU13B2.Dyadic.InternalTree.Loom
