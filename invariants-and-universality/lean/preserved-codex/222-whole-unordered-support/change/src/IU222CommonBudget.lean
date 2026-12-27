import IU222AllDepthRead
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

theorem finite_ceiling {Q : N M → N M → Prop} (q : SeqDef M Q)
    (up : ∀ i b c, b ≤ c → Q i b → Q i c) (n : N M) (h : ∀ i, i < n → ∃ b, Q i b) :
    ∃ c, ∀ i, i < n → Q i c := by
  let v := fun i => minim (Q i)
  have k : Inside v := graph_exists (minD (P:=fun t => Q (asN M t))
    (q (Num.norm (V.root M)).up (Num.norm (V.last _))))
  obtain ⟨c,a⟩ := finite_bound k n
  exact ⟨c,fun i e => up i (v i) c (a i e) (min_spec (fun j => q (Num.const i) j) (h i e)).1⟩

def BundleCost (k : N M) (f : Fn M) (G : M.obj) (n : N M) (E : Real M)
    (T : N M → Real M → N M) (o d : N M) (g : Fn M) (r : Real M) (j b u : N M) :=
  motionSum (Domain k f n E) (residual k) (observe k f (received G T)) (lifted k f G n)
    o d g (hi j) b u (install (f (lo j)) r)

def Permit (k : N M) (f : Fn M) (n : N M) (E : Real M) (o d : N M)
    (r : Real M) (j : N M) :=
  lo j < n ∧ PreservesBlocks o d (hi j) ∧ Domain k f n E (install (f (lo j)) r)

theorem permitD (h : Chart k f) (n : N M) (E : Real M) (o d : N M) (r : Real M) :
    LocalPred M (Permit k f n E o d r) := by
  intro Γ A j a
  apply D.and (a.lo.lt (Num.const _))
  apply D.and _ (domainD h n E (installD ((FnV.fixed h.1).call a.lo) (RV.const r)))
  apply D.allN; apply allR; apply allR
  let b := baseD (Num.const o) (Num.const d) (Num.norm (V.last A)).up.up
  let s := (RV.view (V.last A.up)).up
  let t := RV.view (V.last A.up.up)
  let q := a.hi.up.up.up
  exact (agreeD (acts q s) (acts q t) b).iff (agreeD s t b)

theorem bundleCostD (h : Chart k f) (G : M.obj) (n : N M) (E : Real M) (t : Indices M T)
    (o : N M) (e : Chart d g) (r : Real M) {j b u : Γ → N M}
    (a : Num A j) (v : Num A b) (w : Num A u) :
    Num A (fun z => BundleCost k f G n E T o d g r (j z) (b z) (u z)) :=
  motionSumD (domainD h n E) (residualD k) (observeD h (receivedD G t))
    (liftedD h G n) o e a.hi v w (installD ((FnV.fixed h.1).call a.lo) (RV.const _))

theorem bundle_budget (h : Chart k f) (G : M.obj) (n : N M) (E : Real M) (t : Indices M T)
    (o : N M) (e : Chart d g) (r : Real M)
    (z : ∀ i, i < n → ∀ a, TaggedMotion k f G n E T o d g a (install (f i) r))
    (l : N M) :
    ∃ c, ∀ u, ∃ m, ∀ b, m ≤ b → ∀ j, j < l → Permit k f n E o d r j →
      BundleCost k f G n E T o d g r j b u ≤ weighted c (square b) := by
  let H := Permit k f n E o d r
  let K := BundleCost k f G n E T o d g r
  let Q := fun j c => H j → ∀ u, ∃ m, ∀ b, m ≤ b → K j b u ≤ weighted c (square b)
  have q : SeqDef M Q := by
    intro Γ A j c a v
    let u := (Num.norm (V.last A)).up.up
    let m := (Num.norm (V.last A.up)).up
    let b := Num.norm (V.last A.up.up)
    exact (permitD h n E o d r a).imp (D.allN (D.exN (D.allN ((m.le b).imp
      ((bundleCostD h G n E t o e r a.up.up.up b u).le (weightedD v.up.up.up (weightedD b b)))))))
  have up : ∀ j c C, c ≤ C → Q j c → Q j C := by
    intro j c C y a p u
    obtain ⟨m,w⟩ := a p u
    exact ⟨m,fun b f => ll (w b f) (wt_monoL _ y)⟩
  have one (j : N M) (_ : j < l) : ∃ c, Q j c := by
    by_cases y : H j
    · obtain ⟨c,v⟩ := z _ y.1 _ y.2.1 y.2.2
      exact ⟨c,fun _ => v⟩
    exact ⟨0,fun t => (y t).elim⟩
  obtain ⟨c,u⟩ := finite_ceiling q up l one
  refine ⟨c,fun horizon => ?_⟩
  let R := fun j m => H j → ∀ b, m ≤ b → K j b horizon ≤ weighted c (square b)
  have d₀ : SeqDef M R := by
    intro Γ A j m a v
    let b := Num.norm (V.last A)
    exact (permitD h n E o d r a).imp (D.allN ((v.up.le b).imp
      ((bundleCostD h G n E t o e r a.up b (Num.const _)).le (weightedD (Num.const _) (weightedD b b)))))
  have two (j : N M) (y : j < l) : ∃ m, R j m := by
    by_cases p : H j
    · obtain ⟨m,v⟩ := u _ y p horizon
      exact ⟨m,fun _ => v⟩
    exact ⟨0,fun t => (p t).elim⟩
  obtain ⟨m,y⟩ := finite_ceiling d₀ (fun _ _ _ z v w b g => v w b (ll z g)) l two
  exact ⟨m,fun b a j u p => y j u p b a⟩

end IU222FO.Decode
