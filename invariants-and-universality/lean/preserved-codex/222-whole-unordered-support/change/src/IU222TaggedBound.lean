import IU222MovingCosts
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {G : M.obj} {x C E r s : Real M} {f g : Fn M} {T : N M → Real M → N M}
    {n k a b d j i u o : N M}

def TaggedMotion (k : N M) (f : Fn M) (G : M.obj) (n : N M) (E : Real M)
    (T : N M → Real M → N M) (o d : N M) (g : Fn M) :=
  MotionBound (Domain k f n E) (residual k) (observe k f (received G T)) (lifted k f G n) o d g

theorem tagged_motion (ad : AD M) (z : Obstruction x n G C E) (h : Chart k f)
    (l : n ≤ pow k) (t : Indices M T) (o : N M) (v : 0 < d) (e : Chart d g) (a : N M) :
    AE M (TaggedMotion k f G n E T o d g a) := by
  have c := tagged_change z h t a
  let P := Domain k f n E
  let X := residual k
  let Y := observe k f (received G T)
  let Z := observe k f (shifted G n a T)
  let L := lifted k f G n
  have w : Signals M L := liftedD h G n
  apply (square_change ad c o v e).imp
  intro r q y p
  obtain ⟨B,u⟩ := q p
  refine ⟨B,fun N => ?_⟩
  obtain ⟨m,s⟩ := u N
  refine ⟨m,fun b j => ?_⟩
  have A : motionSum P X Y L o d g a b N r = distanceSum P X Y Z o d b g N r := by
    apply tally_agrees (F:=motionRow P X Y L o d g a b) (H:=rowGap P X Y Z o d b g)
      (fun i r => motionRowD c.domain c.input c.left w o e (Num.const a) (Num.const b) i r)
      (fun i r => rowGapD c.domain c.input c.left c.right o e (Num.const b) i r)
    intro i _
    apply tally_agrees (F:=fun m => motionCost P X Y L o d a b i (g m))
      (H:=fun m => scoreGap P X Y Z o d b i (g m))
      (fun m r => motionCostD c.domain c.input c.left w o d (Num.const a) (Num.const b)
        (Num.const i) ((FnV.fixed e.1).call m) r)
      (fun m r => scoreGapD c.domain c.input c.left c.right o d (Num.const b) (Num.const i)
        ((FnV.fixed e.1).call m) r)
    intro m w
    unfold motionCost scoreGap P X Y Z L
    rw [rank_transport ad z h l t (y i) (y (S i)) p (chart_level e w) b]
  exact ll (.inl A) (s b j)

theorem codes_ae {Q : N M → Real M → Prop} (ad : AD M) (q : ChoiceDef M Q)
    (z : ∀ i, AE M (Q i)) : AE M (fun r => ∀ i, Q i r) := by
  have v : Region M (fun r => ∀ i, Q i r) := by
    intro Γ A r a; exact D.allN (q (Num.norm (V.last _)) a.up)
  apply (raw_law ad v).mpr
  intro k
  have d : ChoiceDef M (fun i r => ¬Q i r) := fun i r => (q i r).neg
  exact (thin_sum ad d (k:=k) (fun i =>
    (raw_law ad (fun r => q (Num.const i) r)).mp (z i) _)).sub (fun _ => not_forall.mp)

/-- The tagged law is returned on the original fair tape, with all
labels and every internally coded block-preserving command together. -/
theorem tagged_all (ad : AD M) (z : Obstruction x n G C E) (h : Chart k f)
    (l : n ≤ pow k) (t : Indices M T) (o : N M) (v : 0 < d) (e : Chart d g) :
    AE M (fun r => Safe E r ∧ ∀ i, i < n → ∀ a,
      TaggedMotion k f G n E T o d g a (install (f i) r)) := by
  have q : ChoiceDef M (TaggedMotion k f G n E T o d g) :=
    motionBoundD (domainD h n E) (residualD k) (observeD h (receivedD G t)) (liftedD h G n) o e
  have u : ChoiceDef M (fun i r => ∀ a, TaggedMotion k f G n E T o d g a (install (f i) r)) := by
    intro Γ A i r m w
    exact D.allN (q (Num.norm (V.last _)) (installD ((FnV.fixed h.1).call m.up) w.up))
  apply ((safe_code ad z.small).1).both
  apply (uniform_iff ad h l u).mp
  apply (codes_ae ad q (tagged_motion ad z h l t o v e)).imp
  intro r w _
  rw [chart_round h]
  exact w

end IU222FO.Decode
