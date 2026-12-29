import RR.ModelColumnCorrelation
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Joint Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {Q F C : N M → N M → Prop} {d n r k a u : N M} {f g x y : Fn M}

/-- Uniform bounded sums with each row defined from an internal
binary relation. Both the inner and outer lengths may be nonstandard. -/
theorem accum_param {b : Γ → Fn M}
    (v : Num A i) (w : FnV A b) : Num A (fun z => accum (b z) (i z)) := by
  apply Num.iter (s:=fun z => addRow (b z)) (Num.const _) v
  exact (Num.norm (V.last _)).add (w.up.up.call (Num.norm (V.last _)).up)

theorem one_term (v : Inside f) (l : k < n) : f k ≤ accum f n := by
  apply D.ind (r:=fun i => k < i → f k ≤ accum f i) _ _ _ n l
  · let t := Num.norm (V.root M)
    exact ((Num.const _).lt t).imp ((Num.const _).le (accumD v t))
  · exact fun h => (lt0 _ h).elim
  intro i h a
  rw [accum_s v]
  rcases ltS.mp a with rfl|a
  · exact leQ _ _
  exact ll (h a) (leP _ _)

theorem sum_sub (v : Inside f) (t : Inside g) (l : ∀ i, i < n → f i ≤ g i) :
    accum f n ≤ accum g n := by
  apply D.ind (r:=fun i => i ≤ n → accum f i ≤ accum g i) _ _ _ n (refl _)
  · let w := Num.norm (V.root M)
    exact (w.le (Num.const _)).imp ((accumD v w).le (accumD t w))
  · intro _
    rw [accum_zero v,accum_zero t]
    exact refl _
  intro i h a
  rw [accum_s v,accum_s t]
  exact sum_mono (h (ll (.inr (next _)) a)) (l _ (Sle.mp a))

theorem closeD (v : Inside f) (a : Num A i) (k : N M) :
    D A (fun z => Close f (i z) k) := by
  have y {Δ : Type u} {H : Ctx M Δ} {w t : Δ → N M} (h : Num H w) (b : Num H t) :
      Num H (fun z => numerator (w z) (t z)) :=
    Num.cond (b.lt h.lo) (h.look b) (Num.const _)
  let t := Num.norm (V.last A)
  apply D.and (D.allN ((y a.up t).le (stretchD (Num.const _) a.lo.up)))
  apply D.allN
  apply D.allN
  let n := Num.norm (V.last A.up)
  have r := (FnV.fixed v).call (t.up.cp n)
  have s := stretchD (y a.up.up t.up) n
  exact (s.le (stretchD r.hi a.lo.up.up)).and
    ((stretchD (stretchD r.lo a.lo.up.up) (Num.const k)).le
      ((stretchD s (Num.const _)).add (stretchD (Num.const _) ((n.add a.lo.up.up).add t.up))))

theorem coeffD (c : SeqDef M C) (a : Num A i) (b : Num A j) :
    Num A (fun z => coefficient C (i z) (j z)) := by
  have t (v : N M) := countD (P:=fun z w => C (i z) w ∧ bit (sample w) (j z) = v)
    ((c a.up (Num.norm (V.last A))).and
      ((bitD (sampleD (Num.norm (V.last A))) b.up).eq (Num.const v)))
  exact ((t 1).cut (t 0)).add ((t 0).cut (t 1))

def contribution (C : N M → N M → Prop) (f : Fn M) (j i k : N M) :=
  if Close f k j then square (coefficient C i k) else 0

def ballEnergy (C : N M → N M → Prop) (f : Fn M) (j K n : N M) :=
  accum (fun i => accum (contribution C f j i) K) n

theorem contributionD (c : SeqDef M C) (v : Inside f) (k : N M) (a : Num A i) (b : Num A j) :
    Num A (fun z => contribution C f k (i z) (j z)) :=
  Num.cond (closeD v b k) (timesD (coeffD c a b) (coeffD c a b)) (Num.const _)

theorem selected_energy (c : SeqDef M C) (v : Inside f) (w : Inside x)
    (q : ∀ i, i < n → Close f (x i) k) (t : ∀ i, i < n → x i < d) :
    accum (fun i => square (coefficient C i (x i))) n ≤ ballEnergy C f k d n := by
  let i := Num.norm (V.root M)
  have h := coeffD c i ((FnV.fixed w).call i)
  unfold ballEnergy
  apply sum_sub
  · exact graph_exists (timesD h h)
  · apply graph_exists
    apply accum_param (Num.const d)
    exact contributionD c v k i.up (Num.norm (V.last _))
  intro a l
  have g : Inside (contribution C f k a) := graph_exists (contributionD c v k (Num.const _) i)
  have p := one_term g (t a l)
  rwa [contribution,ite_eq_left (q a l)] at p

end RR.Internal.Rounding
