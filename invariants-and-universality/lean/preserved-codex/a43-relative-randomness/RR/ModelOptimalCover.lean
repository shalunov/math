import RR.ModelFixedPrograms
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {P : Real M → Prop} {U V : Real M} {n m k b a : N M}

def Envelops (P : Real M → Prop) (U : Real M) := ∀ r, P r → OpenAt U 0 r

theorem envelopesD (d : Region M P) : Region M (Envelops P) := by
  intro Γ A x h
  apply allR
  let r := RV.view (V.last A)
  exact (d r).imp (openD h.up (Num.const 0) r)

theorem vanishing_cover (h : Envelops P U) (v : IU821FO.Below U (plus k m) (pow m)) :
    Thin P k := by
  obtain ⟨W,w⟩ := mark_set (fun _ z => Mark U 0 z)
    (markD (RV.const U) (Num.const 0) (Num.norm (V.root M)).hi)
  refine ⟨W,(bound_iff _ _).mpr ?_,fun r s => ?_⟩
  · intro n
    have y : Hit W k n = Hit U 0 n := by funext x; simp only [Hit,w]
    rw [charge,y]
    apply cancel_stretch (n:=m)
    rw [← stretch_assoc,← scaled_pow]
    exact (total _ _).resolve_right (fun t => v ⟨n,.inr t⟩)
  obtain ⟨z,e,t⟩ := h r s
  exact ⟨z,(w _ _).mpr e,t⟩

structure Envelope (P : Real M → Prop) (U : Real M) (k b m : N M) : Prop where
  covers : Envelops P U
  big : S (S (S (S (1:N M)))) ≤ b
  cap : IU821FO.Below U k (S b)
  stage : Reaches U 0 k b m
  minimal : ∀ V, Envelops P V → ∃ n, Reaches V 0 k b n

theorem envelope (d : Region M P) (v : ¬Thin P k) :
    ∃ U b m, Envelope P U (plus k (S (S 1))) b m := by
  obtain ⟨T,h⟩ := mark_set (M:=M) (fun _ z => z = z)
    ((Num.norm (V.root M)).hi.eq (Num.norm (V.root M)).hi)
  have y : Envelops P T := fun r _ => ⟨_,(h _ _).mpr rfl,own r 0⟩
  obtain ⟨U,a,b,u,t⟩ := optimal (envelopesD d) ⟨T,y⟩ (plus k (S (S 1)))
  obtain ⟨m,p⟩ := t U a
  refine ⟨U,b,m,a,?_,u,p,t⟩
  have g : pow (S (S (1:N M))) ≤ b := by
    apply (total _ _).resolve_right
    intro l
    exact v (vanishing_cover a (m:=S (S 1)) (fun ⟨i,r⟩ =>
      u ⟨i,ll (stretch_mono _ (Sle.mpr l)) r⟩))
  apply ll _ g
  simp only [pow,show (1:N M) = S 0 from rfl,stretch_s,stretch_zero,ps,p0]
  exact monoS (monoS (monoS (monoS (monoS (zle _)))))

/-- Any clopen event inside the finite conditioning set and disjoint
from success costs at most one unit at scale k. -/
theorem cheap_hole (h : Envelope P U k b m) {Q : Real M → Prop}
    (p : Region M Q) (l : Local n Q) (g : ∀ r, Q r → stage U 0 m r)
    (e : ∀ r, P r → ¬Q r) :
    stretch (size Q n) k ≤ pow n := by
  obtain ⟨W,w,t⟩ := shrink U 0 0 (P:=fun x => ¬Q x) (fun x => (p x).neg) l.neg.overt
  obtain ⟨i,a⟩ := h.minimal W (fun r v => (t _).mpr ⟨h.covers _ v,e _ v⟩)
  let j := plus i m
  have f : ∀ r, Q r → Gap U W i (plus n j) r := by
    intro r y
    exact ⟨stage_mono (ll (leQ i m) (leQ _ _)) _ (g r y),
      fun z => ((t _).mp (stage_open _ z)).2 y⟩
  have z := ll (stretch_mono k (size_mono p (gapR _ _ _ _) _ f))
    (gap_size h.cap a w (ll (leP i m) (leQ _ _)))
  rw [size_scale p l,stretch_swap,pow,stretch_assoc 1 n j] at z
  exact cancel_stretch z

theorem conditioning_mask (U : Real M) (m : N M) :
    ∃ t, ∀ r, Mask t (Cyl r m) ↔ stage U 0 m r := by
  obtain ⟨t,w⟩ := Finite.mask_of_pred (hit_pred U 0 m) (hit_count U 0 m).bounded
  exact ⟨t,fun r => (w _).trans ⟨from_slice (stageL _ _ _),fun u => ⟨r,rfl,u⟩⟩⟩

end RR.Internal.Representation
