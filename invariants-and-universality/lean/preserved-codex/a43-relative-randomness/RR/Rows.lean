import RR.LocalHull
open Set Filter Topology
open RR.Cube
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic (exprAt)
open scoped Classical
namespace RR.Laws
noncomputable section

abbrev ArraySpace := ℕ → Moment
def family (K : Set Moment) : Set ArraySpace := {x | ∀ i, x i ∈ K}

theorem row_fixed_point (π : Tape → Point) (hπ : Continuous π) (pπ : Function.Surjective π)
    (valid : ℕ → Prop) (M : ℕ → Moment) {K : Set Moment} (k : Convex ℝ K)
    (c : IsCompact K) (b : K.Nonempty) (v : ∀ i, valid i → M i ∈ K)
    (encode : ArraySpace → Point) (ce : Continuous encode) :
    ∃ x ∈ family K, ∀ i, allowed π (exprAt i) valid M (encode x) (x i) := by
  let : MetricSpace ArraySpace := TopologicalSpace.metrizableSpaceMetric _
  have t : Convex ℝ (family K) := by
    intro x hx y hy a d ha hd w i
    exact k (hx i) (hy i) ha hd w
  have a : IsCompact (family K) := isCompact_pi_infinite (fun _ => c)
  obtain ⟨m,hm⟩ := b
  have pick (x : family K) (i : ℕ) : ∃ w ∈ K, allowed π (exprAt i) valid M (encode x) w := by
    by_cases h : total π (exprAt i) valid (encode x)
    · obtain ⟨r,y⟩ := pπ (encode x)
      obtain ⟨n,u⟩ := h r y
      exact ⟨M n,v n u.1,fun _ => subset_convexHull ℝ _ ⟨n,⟨r,y,u⟩,rfl⟩⟩
    exact ⟨m,hm,fun l => False.elim (h l)⟩
  choose F A B using pick
  let G : family K → family K := fun x => ⟨F x,A x⟩
  obtain ⟨x,g⟩ := local_hull t a ⟨fun _ => m,fun _ => hm⟩ G
  refine ⟨x,x.property,fun i h => ?_⟩
  obtain ⟨l,U,o,w,y⟩ := nearby π (exprAt i) valid hπ h
  let H := convexHull ℝ (M '' values π (exprAt i) valid (encode x))
  let Q : Set ArraySpace := {z | z i ∈ H}
  have cq : Convex ℝ Q := by
    intro u hu j hj d e hd he hde
    exact convex_convexHull ℝ _ (show u i ∈ H from hu) (show j i ∈ H from hj) hd he hde
  have cl : IsClosed Q := ((l.image M).isClosed_convexHull ℝ).preimage (continuous_apply i)
  apply g Q cq cl
  have z : ∀ᶠ j : family K in 𝓝 x, encode j ∈ U :=
    (ce.comp continuous_subtype_val).continuousAt.eventually (o.mem_nhds w)
  filter_upwards [z] with j hj
  obtain ⟨s,e⟩ := y _ hj
  exact convexHull_mono (Set.image_mono e) (B j i s)

def rowSlot (i k : ℕ) := Nat.pair (i+1) k
def clip (x : ℝ) : Set.Icc (0:ℝ) 1 := ⟨max 0 (min 1 x),le_max_left _ _,
  max_le zero_le_one (min_le_left _ _)⟩
theorem clip_val {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : (clip x).val = x := by
  simp [clip,min_eq_right h.2,max_eq_right h.1]

def encode (b : Tape) (x : ArraySpace) : Point := fun k =>
  if k.unpair.1 = 0 then clip (b k.unpair.2).toNat
  else clip (x (k.unpair.1 - 1) k.unpair.2)

theorem encode_continuous (b : Tape) : Continuous (encode b) := by
  apply continuous_pi
  intro k
  unfold encode
  by_cases h : k.unpair.1 = 0
  · simp only [h,ite_true]; exact continuous_const
  simp only [h,ite_false]
  have u : Continuous (fun x : ArraySpace => x (k.unpair.1 - 1) k.unpair.2) :=
    (continuous_apply (A:=fun _ : ℕ => ℝ) k.unpair.2).comp
      (continuous_apply (A:=fun _ : ℕ => Moment) (k.unpair.1 - 1))
  exact (continuous_const.max (continuous_const.min u)).subtype_mk _

theorem encoded_row (b : Tape) (x : ArraySpace) (i k : ℕ)
    (h : x i k ∈ Set.Icc (0:ℝ) 1) : (encode b x (rowSlot i k)).val = x i k := by
  simp [rowSlot,encode,clip_val h]

theorem encoded_bit (b : Tape) (x : ArraySpace) (i : ℕ) :
    (encode b x (Nat.pair 0 i)).val = (b i).toNat := by
  cases h : b i <;> simp [encode,h,clip]
end
end RR.Laws
