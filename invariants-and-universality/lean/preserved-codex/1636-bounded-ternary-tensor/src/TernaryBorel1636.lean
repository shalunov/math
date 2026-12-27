import TernaryAddition1636

/-! The stream domain and all ternary operations use the original
Boolean Borel algebra on Cantor names. -/
noncomputable section
namespace IU.Model1636.Hosts.Ternary.Chart
open Steps IU1632 IU1633 RealCount IU1645
open Binary.Chart (Args BP BR Page substitute borel_coincide)
open Binary (duo)
open scoped Classical
variable {A U I M : Type} [CompleteBooleanAlgebra A]
  {x : Args A U → Page A I} {y : Args A U → Page A M}

def BD (d : Args A U → D A) : Prop := ∀ k, Borel fun t => (d t).piece k
def BY (v : Args A U → Y A) : Prop := ∀ n, BD fun t => v t n
theorem BY.codes {v : Args A U → Y A} (h : BY v) : BR fun t => bits (v t) :=
  fun n => h n.unpair.2 _
theorem borel_cut {a : IU1633.Test A U} {d e : Args A U → D A}
    (ha : Borel a) (hd : BD d) (he : BD e) :
    BD (fun t => cutD (a t) (d t) (e t)) := by
  intro k
  change Borel (fun t => ⨆ i : ULift.{0} Bool, (if i.down then a t else (a t)ᶜ) ⊓
    (if i.down then d t else e t).piece k)
  refine Borel.union _ fun i => ?_
  split
  · exact ha.inf (hd k)
  exact ha.neg.inf (he k)

theorem borel_read {a : Args A U → RealName A} (ha : BR a) : BY (fun t => asY (a t)) :=
  fun _ => borel_cut (ha _) (fun _ => Borel.const _)
    (borel_cut (ha _) (fun _ => Borel.const _) (fun _ => Borel.const _))

theorem BY.add {a b : Args A U → Y A} (ha : BY a) (hb : BY b) :
    BY (fun t => a t + b t) := by
  intro n k
  change Borel (fun t => ⨆ i, (a t n).piece i ⊓
    ⨆ j, (b t n).piece j ⊓ (Test.atom (i+j) : D A).piece k)
  exact Borel.union _ fun i => (ha n i).inf (Borel.union _ fun j => (hb n j).inf (Borel.const _))

theorem BY.scale {a : Args A U → Y A} (ha : BY a) (k : K) :
    BY (fun t => k • a t) := by
  rcases casesK k with rfl|rfl|rfl
  · simp only [zero_smul]
    exact fun _ _ => Borel.const _
  · simpa only [one_smul] using ha
  simpa only [add_smul,one_smul] using ha.add ha

theorem sum_bits [Fintype I] {f : Args A U → I → Y A}
    (hf : ∀ i, BY (fun t => f t i)) : BY (fun t => ∑ i, f t i) := by
  suffices ∀ s : Finset I, BY (fun t => ∑ i ∈ s, f t i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ _ => Borel.const _
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

def valid (z : RealName A) := coincide z (bits (asY z))

theorem valid_borel {a : Args A U → RealName A} (ha : BR a) : Borel (fun t => valid (a t)) :=
  borel_coincide ha (borel_read ha).codes

theorem valid_point {r : V → RealName A} (hr : Bijection r) (p : A) (x : Point A) :
    (out hr).has p x ↔ p ≤ valid (realOfColor r x) := by
  rw [valid,below]
  change p ≤ x.agree (writeY hr (readY r x)) ↔ Agree p (realOfColor r x) (bits (readY r x))
  rw [← write_real hr (readY r x)]
  exact ⟨paste_congr r,paste_reflect hr⟩

theorem valid_surj {r : V → RealName A} (hr : Bijection r) (p : A)
    (a : RealName A) (ha : p ≤ valid a) : ∃ x, (out hr).has p x ∧ Agree p a (realOfColor r x) :=
  ⟨_,typed_write hr _ (asY a),by rw [write_real]; exact below.mp ha⟩

def tensor [Fintype I] [Fintype M] (F : Operation A (Fin 2)) (κ : I → NZ) (σ : M → NZ)
    (a : Page A I) (b : Page A M) : Y A :=
  ∑ i, ∑ j, (κ i).val • ((σ j).val • asY (F.run (duo (a i 1) (b j 1))))

theorem borel_tensor [Fintype I] [Fintype M] (F : Operation A (Fin 2))
    (κ : I → NZ) (σ : M → NZ) (hx : BP x) (hy : BP y) :
    BY (fun t => tensor F κ σ (x t) (y t)) := by
  unfold tensor
  refine sum_bits (fun i => sum_bits fun j => BY.scale (BY.scale (borel_read ?_) _) _)
  intro n
  exact substitute (F.borel n) (fun t => duo (x t i 1) (y t j 1)) (by
    intro k
    fin_cases k
    · exact hx i 1
    exact hy j 1)

end IU.Model1636.Hosts.Ternary.Chart
