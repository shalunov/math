import IU11121Foundation
import CohenQuotientReplacement16410

/-! Use ground collection once, on the product of the raw child
bound with the complete set of conditions. All formulas and all
parameters are from the original membership language. -/
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {R : Forcing.Order V.toSets}
open IU16410.CohenRealization.BinaryNames (childBound childBound_has)
variable (A : Presentation R) {G : Set V.obj} (g : Generic R G)

def Request (V : ZFCModel.{0}) (φ : Formula) : GroundRelation V :=
  fun s z w => ∃ u p, z = V.ordered u p ∧
    Interpret V (s 0) (push w (push u (fun i => s (i+1)))) φ p

theorem dRequest (V : ZFCModel.{0}) (φ : Formula) : InternallyCodedRelation V (Request V φ) := by
  intro ι z w
  unfold Request
  apply D.some
  apply D.some
  apply D.both (D.orderedEq V (z+2) 1 0)
  refine (dPush V φ (ι 0+2) 0 (w+2) (push 1 (fun i => ι (i+1)+2))).congr ?_
  intro s
  have h : (fun i => s (push 1 (fun i => ι (i+1)+2) i)) =
      push (s 1) (fun i => s (ι (i+1)+2)) := by funext i; cases i <;> rfl
  rw [h]

def rename (r : ℕ → ℕ) : Formula → Formula
  | .eq i j => .eq (r i) (r j)
  | .mem i j => .mem (r i) (r j)
  | .bot => .bot
  | .imp p q => .imp (rename r p) (rename r q)
  | .all p => .all (rename (push 0 (fun i => r i+1)) p)

theorem renamed {X : Type} (e : X → X → Prop) (s : ℕ → X) (r : ℕ → ℕ) (φ : Formula) :
    (rename r φ).holds e s ↔ φ.holds e (s ∘ r) := by
  induction φ generalizing s r with
  | eq | mem | bot => exact Iff.rfl
  | imp _ _ h k => exact imp_congr (h _ _) (k _ _)
  | all p ih =>
    apply forall_congr'
    intro x
    apply (ih (push x s) _).trans
    rw [show push x s ∘ push 0 (fun i => r i+1) = push x (s ∘ r) from by
      funext i; cases i <;> rfl]

include A
theorem collect (φ : Formula) (s : ℕ → g.Domain) (x : g.Domain) :
    ∃ B, ∀ u, g.mem u x → (∃ w, φ.holds g.mem (push w (push u s))) →
      ∃ w, g.mem w B ∧ φ.holds g.mem (push w (push u s)) := by
  obtain ⟨a,rfl⟩ := as_name g x
  obtain ⟨e,rfl⟩ := as_env g s
  obtain ⟨T,t⟩ := V.cartesian (childBound V a) A.carrier
  obtain ⟨W,hW⟩ := ground_internal_witness_bound (ground_transitive_cover V) (dRequest V φ)
    (push A.edges e) T
  obtain ⟨B,hB⟩ := image A g W
  refine ⟨B,?_⟩
  rintro u h ⟨w,f⟩
  obtain ⟨v,p,hp,vp,rfl⟩ := (g.members _ _).mp h
  obtain ⟨z,rfl⟩ := as_name g w
  rw [← on_push,← on_push] at f
  obtain ⟨q,hq,k⟩ := (g.truth _ _).mp f
  obtain ⟨r,hr,rp,rq⟩ := g.directed p hp q hq
  have uT := (t (V.ordered v r)).mpr ⟨v,r,childBound_has vp,(A.valid _).mpr rp.1,rfl⟩
  have req : Request V φ (push A.edges e) (V.ordered v r) z :=
    ⟨v,r,rfl,(interpret_iff A φ _ rp.1).mpr (monotone R _ _ k rq)⟩
  obtain ⟨y,hy,v',r',eq,yes⟩ := hW _ uT ⟨z,req⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  refine ⟨g.name y,(hB _).mpr ⟨y,hy,rfl⟩,?_⟩
  rw [← on_push,← on_push]
  exact (satisfaction A g _ _).mpr ⟨r,hr,yes⟩

theorem replacement (φ : Formula) (s : ℕ → g.Domain) (x : g.Domain)
    (uniq : ∀ u, g.mem u x → ∃ y, φ.holds g.mem (push y (push u s)) ∧
      ∀ z, φ.holds g.mem (push z (push u s)) → z = y) :
    ∃ b, ∀ y, g.mem y b ↔ ∃ u, g.mem u x ∧ φ.holds g.mem (push y (push u s)) := by
  obtain ⟨B,hB⟩ := collect A g φ s x
  let r := push 1 (push 0 (fun i => i+3))
  let test := Syntax.ex (Syntax.both (.mem 0 2) (rename r φ))
  obtain ⟨b,h⟩ := separation A g test (push x s) B
  have eval (y : g.Domain) : test.holds g.mem (push y (push x s)) ↔
      ∃ u, g.mem u x ∧ φ.holds g.mem (push y (push u s)) := by
    change (¬ ∀ u, ¬ (¬ (g.mem u x → ¬ (rename r φ).holds g.mem (push u (push y (push x s)))))) ↔ _
    simp only [not_forall,not_not,exists_prop,renamed]
    apply exists_congr
    intro u
    rw [show push u (push y (push x s)) ∘ r = push y (push u s) from by
      funext i; rcases i with _|(_|_) <;> rfl]
  refine ⟨b,fun y => (h y).trans ((and_congr_right fun _ => eval y).trans
    ⟨And.right,fun m => ⟨?_,m⟩⟩)⟩
  obtain ⟨u,ux,f⟩ := m
  obtain ⟨w,wB,hf⟩ := hB u ux ⟨y,f⟩
  obtain ⟨z,_,only⟩ := uniq u ux
  exact ((only w hf).trans (only y f).symm) ▸ wB

end IU11121.Extension
