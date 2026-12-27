import IU222StraightProfiles
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


variable {T L : N M → Real M → N M} {f g : Fn M} {a z : N M} {W : Stream M}

def Stable (U : Stream M) :=
  StreamD M U ∧ ∀ j c, 0 < c → ∀ z, weighted (U z j) c ≤ plus (weighted (U c j) z) c

theorem stable_trace (h : Chart k f) (G : M.obj) (E : Real M) (n : N M)
    (t : Indices M T) (b d : N M) (r : Real M) (i : N M) (v : Real M) :
    Stable (traceAt k f G E n T b d r i v) := by
  refine ⟨traceAtD h G E n t b d r i v,fun j c l z => ?_⟩
  exact grid_cross (domainD h n E) (residualD k) (observeD h (receivedD G t))
    (digitTests (residualD k)) (digitQuery b d j (displaced b d j r v))
    (baseAt b d j) (install (f i) r) l z

variable {U V : Stream M} {c : N M}

theorem trace_scale (u : Stable U) (v : Stable V) (l : 0 < z) (e : z ≤ c) (m : N M) :
    weighted (Dist U V z m) (square c) ≤
      plus (weighted (Dist U V c m) (twice (square z))) (weighted m (weighted (eight M) (square c))) := by
  apply tally_scale (traceCostD u.1 v.1 z) (traceCostD u.1 v.1 c)
  intro j _
  have h := grid_gap (u.2 j c (tll l e) z) (v.2 j z l c) (v.2 j c (tll l e) z) (u.2 j z l c) e
  rw [← gap_mul,← gap_mul] at h
  have g : square _ ≤ _ := ll (rectangle h h) (square_sum _ _)
  rw [square_mul,square_mul,square_twice,twice_add] at g
  rw [mul_twice,eight,four,twice_mul,twice_mul,twice_mul,one_mul]
  exact g

theorem close_cofinal (u : Stable U) (v : Stable V) (a : N M)
    (h : ∀ m j, ∃ c, j ≤ c ∧ Dist U V c m ≤ weighted a (square c)) : Close U V := by
  refine ⟨plus (twice a) (eight M),fun m => ⟨S m,fun z e => ?_⟩⟩
  obtain ⟨c,w,t⟩ := h m z
  have l := llt (zle _) (Sle.mp e)
  have r := tll l w
  have g : m ≤ square z := by
    have A := rectangle (.inr (Sle.mp e)) (Sle.mpr l)
    rwa [show S (0:N M) = 1 from rfl,wt_one] at A
  apply cancel_right (wt_positive r r)
  apply ll (trace_scale u v l w m)
  rw [wt_left_add,wt_left_add,← wt_assoc m]
  apply sum_mono
  · apply ll (wt_monoL _ t)
    rw [mul_twice,wt_swap,twice_mul,twice_mul]; exact refl _
  rw [wt_comm _ (eight M)]
  exact wt_monoL _ (wt_monoR _ g)

theorem separate (u : Stable U) (v : Stable V) (e : ¬Close U V) (a : N M) :
    ∃ m, ∀ l, m ≤ l → ∀ z, m ≤ z → weighted a (square z) < Dist U V z l := by
  have h := mt (close_cofinal u v a) e
  obtain ⟨i,t⟩ := not_forall.mp h
  obtain ⟨j,q⟩ := not_forall.mp t
  refine ⟨plus i j,fun l p z w => ?_⟩
  have d := (split_lt (weighted a (square z)) (Dist U V z i)).resolve_right
    (fun f => q ⟨z,ll (leQ _ _) w,f⟩)
  exact tll d (tally_mono (traceCostD u.1 v.1 z) (ll (leP _ _) p) (tag 0))

end Directions
end IU222FO.Decode
