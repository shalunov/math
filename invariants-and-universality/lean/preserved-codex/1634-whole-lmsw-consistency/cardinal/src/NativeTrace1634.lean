import NativeSmallSets1634

/-! Separate two disjoint small sets of letters by observing a small
set of bits of a ground injection into a power set. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

noncomputable section
variable {V : ZFCModel.{0}} {A B k K X S f : V.obj}

def traceSet (V : ZFCModel.{0}) (f S x : V.obj) :=
  (V.defineSet S (fun i => V.mem i (V.ev f x))
    (DP.mem (DF.input _) (DF.const _ _))).choose

theorem trace_iff (V : ZFCModel.{0}) (f S x i : V.obj) :
    V.mem i (traceSet V f S x) ↔ V.mem i S ∧ V.mem i (V.ev f x) :=
  (V.defineSet S (fun i => V.mem i (V.ev f x))
    (DP.mem (DF.input _) (DF.const _ _))).choose_spec i

theorem traceDF {Y : Type} {C : V.Ctx Y} {s x : Y → V.obj} (f : V.obj)
    (u : DF C s) (a : DF C x) :
    DF C (fun t => traceSet V f (s t) (x t)) := by
  apply DF.graph
  have d : DP (bindC C) (fun y => ∀ i, V.mem i y.2 ↔
      V.mem i (s y.1) ∧ V.mem i (V.ev f (x y.1))) := by
    apply DP.every
    exact (DP.mem (DF.here _) (DF.here _).up).iff
      ((DP.mem (DF.here _) u.up.up).both
        (DP.mem (DF.here _) ((DF.const _ f).ev a.up.up)))
  apply d.congr
  intro z
  exact ⟨fun h => V.laws.ext _ _ fun i => (h i).trans (trace_iff _ _ _ _ _).symm,
    fun h i => by rw [h]; exact trace_iff _ _ _ _ _⟩

def separates (V : ZFCModel.{0}) (f S A B : V.obj) :=
  ∀ x y, V.mem x A → V.mem y B → traceSet V f S x ≠ traceSet V f S y

theorem separating_set (ik : V.InfiniteCard k) (m : V.Map f X (V.power K)) (inj : V.InjOn f X)
    (s : V.sub A X) (t : V.sub B X) (a : V.AtMost A k) (b : V.AtMost B k)
    (disj : ∀ x, V.mem x A → ¬ V.mem x B) :
    ∃ S, V.sub S K ∧ V.AtMost S k ∧ separates V f S A B := by
  obtain ⟨D,d⟩ := V.cartesian A B
  obtain ⟨r,u⟩ := V.defineRel D K (fun z i =>
    ¬ (V.mem i (V.ev f (π₀ V z)) ↔ V.mem i (V.ev f (π₁ V z)))) (by
      apply DP.neg
      exact (DP.mem (DF.here _) ((DF.const _ f).ev (fieldDF V false (DF.here _).up))).iff
        (DP.mem (DF.here _) ((DF.const _ f).ev (fieldDF V true (DF.here _).up))))
  obtain ⟨g,n,h⟩ := select u (by
    intro z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := (d _).mp hz
    simp only [π₀_pair,π₁_pair]
    by_contra bad
    have eq : V.ev f x = V.ev f y := by
      apply V.laws.ext
      intro i
      by_cases ok : V.mem i K
      · exact Classical.byContradiction fun ne => bad ⟨i,ok,ne⟩
      exact ⟨fun h => (ok ((V.laws.power_spec _ _).mp (ev_mem m (s _ hx)) _ h)).elim,
             fun h => (ok ((V.laws.power_spec _ _).mp (ev_mem m (t _ hy)) _ h)).elim⟩
    have xy := ev_inj m inj (s _ hx) (t _ hy) eq
    exact disj _ hx (xy.symm ▸ hy))
  obtain ⟨S,j,l⟩ := image_sub (F:=V.ev g) (fun i => (DF.const _ g).ev i) D K
    (fun _ e => ev_mem n e)
  refine ⟨S,?_,IU16410.ZFCModel.trans l (product_low d ik a b),?_⟩
  · intro i hi
    obtain ⟨_,hx,rfl⟩ := (j _).mp hi
    exact ev_mem n hx
  intro x y hx hy eq
  have xy := (d _).mpr ⟨x,y,hx,hy,rfl⟩
  have gxy := h _ xy
  simp only [π₀_pair,π₁_pair] at gxy
  apply gxy
  have hi := (j _).mpr ⟨_,xy,ev_map n xy⟩
  exact ⟨fun q => ((trace_iff V f S y _).mp (eq ▸ (trace_iff _ _ _ _ _).mpr ⟨hi,q⟩)).2,
         fun q => ((trace_iff V f S x _).mp (eq.symm ▸ (trace_iff _ _ _ _ _).mpr ⟨hi,q⟩)).2⟩

end
end IU1634.Native
