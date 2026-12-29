import RR.ModelGate
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Joint Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {B R T E V : Real M} {p q : Op M} {k n d h m j l a b K : N M}
variable {f g u : Fn M} {C : N M → N M → Prop}

def tol (m : N M) := plus m (S m)
def precision (m : N M) := ev (S (tol m))
def mesh (m : N M) := S (S (tol m))

/-- The ungated test is fixed without the target, the recovery
operators or any earlier output bits. The approximation need only
work at a single refinement of the common test horizon. -/
theorem grid_decorrelation
    (v : Inside u) (w : Inside f) (y : Inside g)
    (t : Lists (Level (S d)) (pow (S d)) f)
    (o : Lists (Outside (S d) n) (pow (plus (S d) n)) g)
    (e : extent (S m) h ≤ d) (m₀ : m < n)
    (s : Small E) (K₀ : mesh m ≤ K) (r : ∀ x, ¬stage E K h x → safe (focus p) R T x m < h)
    (z : ∀ x, Close u (safe (focus p) R T x m) j)
    (c : SeqDef M C) (sub : ∀ i w, C i w → testRow B q f g k n m h i w)
    (err : stretch (gridSize (no (testRow B q f g k n m h) C) (pow (plus (S d) n)))
      (mesh m) ≤ stretch (pow (plus (S d) n)) h)
    (mass : stretch (ballEnergy C u j h (pow (plus (S d) n))) (precision m) ≤
      stretch (stretch (pow (plus (S d) n)) h) h) :
    ¬Discrepancy B R T q (focus p) f k n (S d) m := by
  intro bad
  let N₀ := pow (plus (S d) n)
  let F := mixed (cell B R T q (focus p) f k n m) f g (S m) h (S d)
  let Q := compareBit R T p f g m h (S d)
  let U := testRow B q f g k n m h
  let P := fun i => i < N₀ ∧ gate R T p f g m i ∧
    ¬stage E K h (sample (f (lo (g i))))
  have f₀ : SeqDef M F := mixedD (Rounding.cell_def B R T q (focus p) w k n m) w y _ _ _
  have q₀ : SeqDef M Q := compareD R T p w y _ _ _
  have u₀ : SeqDef M U := testRowD B q w y _ _ _ _
  have p₀ : LocalPred M P := by
    intro Γ A i a
    exact (a.lt (Num.const _)).and ((gateD R T p w y m a).and
      (stageD (RV.const E) (Num.const _) (Num.const _)
        (sampleD ((FnV.fixed w).call ((FnV.fixed y).call a).lo))).neg)
  have c₀ : SeqDef M (gated P C) := gatedD p₀ c
  have y₀ (i w') (l : gated P C i w') : F i w' :=
    (gate_spec B R T q p k t o e m₀ _ _ l.1.1).mpr ⟨l.1.2.1,sub _ _ l.2⟩
  have g₀ : h ≤ S d := ll (cpR _ _) (ll (.inr (next _)) (ll e (.inr (next _))))
  have high := far_cost s w y K t o g₀
  have low : stretch (gridSize (Far E f g K h) N₀) (mesh m) ≤ stretch N₀ h := by
    obtain ⟨b,rfl⟩ := apart K₀
    apply ll _ high
    rw [stretch_assoc]
    exact grows _ _
  have e₀ : stretch (gridSize (no F (gated P C)) N₀) (S (tol m)) ≤ stretch N₀ h := by
    apply grid_union (noD f₀ c₀) (noD u₀ c) (farD E w y K h) (fun _ _ x => x.1.1)
      (fun _ _ x => x.1.1) (fun _ _ x => x.1) _ err low
    intro i w' l g'
    obtain ⟨u₁,u₂⟩ := (gate_spec B R T q p k t o e m₀ _ _ l).mp g'.1
    by_cases h₀ : stage E K h (sample (f (lo (g i))))
    · exact .inr ⟨u₂.1,h₀⟩
    exact .inl ⟨u₂,fun b => g'.2 ⟨⟨l,u₁,h₀⟩,b⟩⟩
  have a₀ := mixed_energy c₀ v q₀ (y:=targetBit g m) (x:=outerIndex R T p f g m)
    (n:=N₀) (k:=j) (h:=h) (fun _ => by unfold targetBit bit; split <;> simp)
    (fun _ _ => z _) (fun _ _ _ z' => r _ z'.1.2.2) (compare_spec R T p t o e)
  have bound := ll (stretch_mono (precision m) (ll a₀ (gated_energy p₀ c v j h N₀))) mass
  exact nlt (signed_bound f₀ c₀ q₀ (fun _ _ h => h.1) y₀ e₀ bound)
    (mixed_discrepancy w y t o e m₀ bad)

end RR.Internal.Rounding
