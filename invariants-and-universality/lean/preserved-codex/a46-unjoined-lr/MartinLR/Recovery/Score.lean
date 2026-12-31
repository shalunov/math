import MartinLR.Recovery.Singleton
import MartinLR.Recovery.Read
import MartinLR.Recovery.Positive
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


/-- U codes the ambient strict observation cuts, W the strict score sublevels.
Their shared address may include the level, table and rational threshold. -/
def FitsScores (U W y r : Real M) :=
  ∀ i, OpenAt U i y → ¬ OpenAt W i r

theorem closed_scores (u : UniformOpen y U) (v : UniformOpen y W) :
    EffectivelyClosed y (FitsScores U W y) := by
  obtain ⟨A,d,q,e⟩ := u.normalize
  obtain ⟨B,l,t,f⟩ := v.normalize
  let G := fun i r => ¬ (stage A (lo i) (hi i) y ∧ stage B (lo i) (hi i) r)
  have z : FitsScores U W y = fun r => ∀ i, G i r := by
    funext r
    apply propext
    constructor
    · exact fun a i w => a _ ((e _ _).mp (stage_open _ w.1)) ((f _ _).mp (stage_open _ w.2))
    intro h i a b
    obtain ⟨n,g⟩ := (covered ..).mp ((e _ _).mpr a)
    obtain ⟨s,p⟩ := (covered ..).mp ((f _ _).mpr b)
    specialize h (cp i (plus n s))
    unfold G at h
    rw [lo_cp,hi_cp] at h
    exact h ⟨stage_mono (leP ..) _ g,stage_mono (leQ ..) _ p⟩
  rw [z]
  apply compact_checks (G:=G) ident.right
  · exact fun _ _ _ a h w =>
      h ⟨w.1,stageL _ _ _ _ _ (fun j g => (a j g).symm) w.2⟩
  exact ((checked_stage d q (accessSelf y) ident.right.left ident.right.right).both
    (t.check l ident.right.left ident.right.right ident.left)).neg

/-- A global depth valid for every hidden tape is not needed. The good
selector is picked *after* the candidate, its hidden rows and its level. -/
theorem score_recovery {Match : N M → Prop}
    (p : EffectivelyClosed x P) (v : P (join m t))
    (h : MartinLof x (join m t)) (l : ∀ r s, P (join r s) → LexLE m r)
    (xy : TLe x y) (piece : EffectivelyClosed x Q) (a : Q (join m t))
    (u : UniformOpen y U) (w : UniformOpen x W)
    (good : FitsScores U W y (join m t))
    (high : ∀ n, ∃ q, Match q ∧ OpenAt U (cp n q) y)
    (low : ∀ r s, Q (join r s) → r ≠ m →
      ∃ n, ∀ q, Match q → OpenAt W (cp n q) (join r s)) :
    TLe (IU8114.jump x) y := by
  obtain ⟨f,d,e⟩ := w
  have b := closed_scores u (W:=W) ⟨_,Computes.trans xy d,e⟩
  apply recover_first p v h l xy (ec_inter (ec_mono piece xy) b) ⟨a,good⟩
  intro r s z
  apply Classical.byContradiction
  intro j
  obtain ⟨n,k⟩ := low r s z.1 j
  obtain ⟨q,o,i⟩ := high n
  exact z.2 _ i (k _ o)

/-- The hidden tape can be a suffix of a finite observed prefix of any
length. These two splits use the established fair binary interleaving. -/
theorem hidden_suffix (h : MartinLof x (join m (join r t))) (d : TLe U x)
    (b : Budget U) {K : N M → Real M → Prop} (e : ∀ j z, K j z ↔ ¬OpenAt U j z) :
    ∃ j, K j t ∧ EffectivelyClosed x (fun z => K j (oddPart (oddPart z))) := by
  obtain ⟨j,a,w⟩ := hidden_piece (vanLambalgen_rev.mp h).1 d b e
  exact ⟨j,a,(Reader.self x).odd.odd.pull w⟩

end MartinLR.Recovery
