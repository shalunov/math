module

public import CarveGraph

@[expose] public section

/-! Direct sharp bound over every field, without using any matrix exponent formula.
All formats that need non-cubic work are cyclic permutations of (2,1,1). -/
noncomputable section
namespace Carve
open MvPolynomial Carve.Model.Integral AD Finset

def rotate {a b c : ℕ} : TestVar a b c → TestVar b c a
  | .inl (i,j) => .inr (.inl (j,i))
  | .inr (.inl (i,k)) => .inr (.inr (i,k))
  | .inr (.inr (k,j)) => .inl (j,k)

variable {F : Type*} [Field F] {a b c n : ℕ}

theorem trace_rotate (F : Type*) [Field F] (a b c : ℕ) :
    rename rotate (trilinear F a b c) = trilinear F b c a := by
  simp only [trilinear, factor, Fintype.sum_prod_type, mul_sum, map_sum, map_mul,
    rename_X, rotate]
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  rw [sum_comm]
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro i _
  ring

namespace Graph
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V] {G : Graph V E}

theorem Projects.rotate (h : G.Projects F n a b c) : G.Projects F n b c a := by
  obtain ⟨f,hf,he⟩ := h
  let g : G.Inputs n → MvPolynomial (TestVar b c a) F := (rename Carve.rotate) ∘ f
  refine ⟨g,fun i => ?_,?_⟩
  · unfold g
    simp only [Function.comp_apply]
    rcases hf i with ⟨v,hv⟩|⟨v,hv⟩
    · rw [← hv]; exact Or.inl ⟨v, ((rename Carve.rotate).commutes v).symm⟩
    · rw [← hv,rename_X]; exact Or.inr ⟨_,rfl⟩
  · have hcomp : (rename (R:=F) (Carve.rotate (a:=a) (b:=b) (c:=c))).comp (aeval f) =
        aeval g := by
      ext i
      simp [g]
    rw [← trace_rotate,← he,← hcomp]; rfl

theorem Route.degree {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
    {H : Graph A B} (R : G.Route H) (a : A) :
    (H.rim {a}).card ≤ (G.rim {R.pole a}).card := by
  choose f hf eq using fun i : ↥(H.rim {a}) => R.reach a i i.2
  have hinj : Function.Injective f := by
    intro i j e
    exact Subtype.ext (Option.some.inj ((eq i).symm.trans ((congrArg R.label e).trans (eq j))))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_embedding (⟨fun i => ⟨f i,hf i⟩,fun _ _ h =>
    hinj (congrArg Subtype.val h)⟩ : ↥(H.rim {a}) ↪ ↥(G.rim {R.pole a}))

theorem Route.ge_three (F : Type*) [Field F] (R : G.Route Theta.graph) : 3 ≤ G.tau F := by
  have h := R.degree 0
  rw [show (Theta.graph.rim {0}).card = 3 by decide] at h
  exact le_trans (by exact_mod_cast h) (G.degree_le_tau F _)

theorem admits_tau (G : Graph V E) (F : Type*) [Field F] : G.Admits F (G.tau F) := by
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := exists_lt_of_csInf_lt (G.admissibles_nonempty F)
    (show G.tau F < G.tau F + ε from lt_add_of_pos_right _ hε)
  obtain ⟨C,hC,cost⟩ := hr.2 (G.tau F + ε - r) (sub_pos.mpr hr')
  exact ⟨C,hC,by simpa only [add_sub_cancel] using cost⟩

theorem formats (h : G.ThetaTest F) (h3 : 3 ≤ G.tau F)
    (hac : a + c ≤ 3) (hbc : b + c ≤ 3) (hab : a + b ≤ 3) :
    Admissible F a b c (G.tau F) := by
  by_cases hs : a + b + c ≤ 3
  · intro ε hε
    obtain ⟨C,hC,cost⟩ := cubic_mm (F:=F) hs (G.tau F + ε - 3) (by linarith)
    exact ⟨C,hC,by simpa only [add_sub_cancel] using cost⟩
  have H : (a=2 ∧ b=1 ∧ c=1) ∨ (a=1 ∧ b=1 ∧ c=2) ∨ (a=1 ∧ b=2 ∧ c=1) := by omega
  have p : ∀ n : ℕ, 0 < n → G.Projects F (n ^ 1) (n ^ a) (n ^ b) (n ^ c) := by
    intro n hn
    rcases H with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · simpa only [pow_one] using h n hn
    · simpa only [pow_one] using (h n hn).rotate
    · simpa only [pow_one] using (h n hn).rotate.rotate
  simpa using G.admissible_of_projects (d:=1) (by decide) p (G.admits_tau F)

variable {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B] [Fintype A] {H : Graph A B}
theorem fast_universal (G : Graph V E) (htest : H.ThetaTest F) (h3 : 3 ≤ H.tau F) {s : Finset V} (carve : G.Carved 3 s) :
    G.Fast F s (H.tau F) := by
  induction carve with
  | empty =>
    intro ε hε
    refine ⟨1,one_pos,fun n hn => ⟨0,_,.nil,fun q => ?_,by simp only [Nat.cast_zero]; positivity⟩⟩
    rw [table, inner_empty, addOver_empty, raw, prod_empty]
    exact Or.inl ⟨1,map_one _⟩
  | leaf v _ =>
    intro ε hε
    refine ⟨1,one_pos,fun n hn => ⟨0,_,.nil,fun q => ?_,by simp only [Nat.cast_zero]; positivity⟩⟩
    rw [table, inner_singleton, addOver_empty, raw, prod_singleton]
    exact Or.inr ⟨_,rfl⟩
  | @join s t hd hs ht h ihs iht =>
    obtain ⟨hac,hbc,hab⟩ := G.splitter hd hs ht h
    intro ε hε
    obtain ⟨A,hA,fa⟩ := ihs ε hε
    obtain ⟨B,hB,fb⟩ := iht ε hε
    obtain ⟨C,hC,fc⟩ := formats htest h3 hac hbc hab ε hε
    refine ⟨A+B+C,by positivity,fun n hn => ?_⟩
    obtain ⟨a,Ta,ba,ha,hca⟩ := fa n hn
    obtain ⟨b,Tb,bb,hb,hcb⟩ := fb n hn
    obtain ⟨c,pc,hcc⟩ := fc n hn
    obtain ⟨U,bu,hu⟩ := replay bb (retain ba)
    have cs : ∀ d : F, algebraMap F _ d ∈ U :=
      fun d => retain bu (retain ba (Or.inl ⟨d,rfl⟩))
    obtain ⟨T,bc,hc⟩ := G.merge_cost MvPolynomial.X (fun _ => (⟨0,hn⟩ : Fin n))
      hd cs (fun q => retain bu (ha q)) (fun q => hu (hb q)) pc
    refine ⟨a+b+c,T,concatenate (concatenate ba bu) bc,hc,?_⟩
    push_cast
    rw [add_mul, add_mul]
    exact add_le_add (add_le_add hca hcb) hcc

/-- Every width-three contraction is no harder than any graph with an edge-disjoint
routing of the double-edge triangle, without assuming a rectangular exponent formula. -/
theorem universal (F : Type*) [Field F] (hc : G.Carved 3 univ) (R : H.Route Theta.graph) :
    G.tau F ≤ H.tau F := by
  have h3 := R.ge_three F
  have htest : H.ThetaTest F := fun q hq => R.projects hq (Theta.thetaTest F q hq)
  apply csInf_le (show BddBelow {r : ℝ | 0 ≤ r ∧ G.Admits F r} from ⟨0,fun r hr => hr.1⟩)
  refine ⟨by linarith,?_⟩
  intro ε hε
  obtain ⟨C,hC,hcost⟩ := fast_universal (H:=H) G htest h3 hc ε hε
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨m,T,ba,ht,cost⟩ := hcost n hn
  refine ⟨m,T,ba,?_,cost⟩
  rw [G.contraction_table (fun _ => ⟨0,hn⟩)]
  exact ht _

/-- Unconditional sharpness, including the simple-graph subclass. -/
theorem diamond_max (F : Type*) [Field F] (hc : G.Carved 3 univ) :
    G.tau F ≤ Diamond.graph.tau F := universal F hc Diamond.route

theorem diamond_equal (F : Type*) [Field F] (hc : G.Carved 3 univ) (R : G.Route Theta.graph) :
    G.tau F = Diamond.graph.tau F :=
  le_antisymm (diamond_max F hc) (universal F Diamond.carved R)

end Graph
end Carve
end

noncomputable section
namespace Carve.Graph
open Finset MvPolynomial AD
open scoped Classical
variable {V E V' E' : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V]
    [DecidableEq V'] [DecidableEq E'] [Fintype E'] [Fintype V']

namespace Route
variable {G : Graph V E} {H : Graph V' E'} (R : G.Route H)
    {n : ℕ} (hn : 0 < n)

variable {F : Type*} [Field F] {I : Type}
local notation "T" => MvPolynomial I F

def freeLift (z : H.Inputs n → T) (v : V) (w : Word n (G.rim {v})) : T :=
  if hv : R.Good hn v w then
    Function.extend R.pole (fun i => z ⟨i, read _ (Classical.choose hv)⟩) (fun _ => 1) v
  else 0

lemma freeLift_valid (z : H.Inputs n → T) (hz : ∀ i, z i ∈ beginSet _ F)
    (v : V) (w : Word n (G.rim {v})) : R.freeLift hn z v w ∈ beginSet _ F := by
  unfold freeLift
  split
  · by_cases h : v ∈ Set.range R.pole
    · obtain ⟨i,rfl⟩ := h
      rw [R.pole.injective.extend_apply]
      exact hz _
    · rw [Function.extend_apply' _ _ _ h]
      exact Or.inl ⟨1,map_one _⟩
  · exact Or.inl ⟨0,map_zero _⟩

lemma product_free (z : H.Inputs n → T) (q : E' → Fin n) :
    (∏ v, R.freeLift hn z v (read _ (R.expand hn q))) =
    ∏ v, z ⟨v, read _ q⟩ := by
  symm
  refine Fintype.prod_of_injective R.pole R.pole.injective _ _ ?_ ?_
  · intro v hv
    have e : R.Good hn v (read _ (R.expand hn q)) := ⟨q,rfl⟩
    rw [freeLift,dif_pos e,Function.extend_apply' _ _ _ hv]
  · intro i
    have e : R.Good hn (R.pole i) (read _ (R.expand hn q)) := ⟨q,rfl⟩
    rw [freeLift,dif_pos e,R.pole.injective.extend_apply]
    rw [R.decode hn i _ _ (Classical.choose_spec e)]

include R hn in
lemma substitution (F : Type*) [Field F] :
    aeval (fun i : G.Inputs n => R.freeLift hn (F:=F) X i.1 i.2)
        (G.contraction F n) = H.contraction F n := by
  rw [contraction, contraction, map_sum]
  simp only [raw,map_prod,aeval_X]
  symm
  refine Fintype.sum_of_injective (R.expand hn) (R.inj hn) _ _ ?_ ?_
  · intro p h
    have hex : ∃ v, ¬R.Good hn v (read _ p) := by
      by_contra! he
      exact h (R.global_of_good hn p he)
    obtain ⟨v,hv⟩ := hex
    apply prod_eq_zero (mem_univ v)
    exact dif_neg hv
  · intro q
    exact (R.product_free hn X q).symm

include R in
theorem monotone (F : Type*) [Field F] : H.tau F ≤ G.tau F := by
  have hp : 0 ≤ G.tau F := le_csInf (G.admissibles_nonempty F) (fun _ h => h.1)
  apply csInf_le (show BddBelow {r : ℝ | 0 ≤ r ∧ H.Admits F r} from ⟨0,fun r hr => hr.1⟩)
  refine ⟨hp,?_⟩
  intro ε hε
  obtain ⟨C,hC,hcost⟩ := G.admits_tau F ε hε
  refine ⟨C,hC,fun t ht => ?_⟩
  obtain ⟨m,U,ba,hu,cost⟩ := hcost t ht
  let f := fun i : G.Inputs t => R.freeLift ht (F:=F) X i.1 i.2
  obtain ⟨W,bw,hw⟩ := transport (aeval f : _ →ₐ[F] _).toRingHom ba (U:=H.start F t) (by
    rintro _ (⟨v,rfl⟩|⟨v,rfl⟩)
    · exact Or.inl ⟨v, ((aeval f).commutes v).symm⟩
    · change aeval f (X v) ∈ H.start F t
      rw [aeval_X]
      exact R.freeLift_valid ht X (fun i => Or.inr ⟨i,rfl⟩) _ _)
  refine ⟨m,W,bw,?_,cost⟩
  rw [← R.substitution ht F]
  exact hw _ hu

end Route
end Carve.Graph
end

/-! The width-three arithmetic gap. The graph-theoretic alternative,
the sharp upper witness, and the matching lower transfer have no external
hypotheses. The numerical endpoints use the separately stated matrix theorem. -/

noncomputable section
namespace Carve.Graph
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V]
    (G : Graph V E) (F : Type*) [Field F]

theorem route_of_failed (hs : G.Subcubic) (hc : ¬G.Carved 3 univ) :
    Nonempty (G.Route K4.graph) := by
  obtain ⟨B,hb,hd,ht⟩ := G.tetra_minor hs hc
  exact tetra_route hb hd ht

theorem projected_of_failed (hs : G.Subcubic) (hc : ¬G.Carved 3 univ) :
    G.TetraTest F := by
  obtain ⟨R⟩ := G.route_of_failed hs hc
  intro q hq
  exact R.projects (pow_pos hq 2) (K4.tetraTest F q hq)

/-- Without any matrix exponent formula, the simple diamond is the largest
width-three example, and K₄ is smallest among subcubic non-examples. -/
theorem extremal :
    (G.Carved 3 univ → G.tau F ≤ Diamond.graph.tau F) ∧
    (¬G.Carved 3 univ → min 4 (K4.graph.tau F) ≤ G.tau F) ∧
    (G.Subcubic → ¬G.Carved 3 univ → K4.graph.tau F ≤ G.tau F) := by
  have hk (hs : G.Subcubic) (hc : ¬G.Carved 3 univ) : K4.graph.tau F ≤ G.tau F := by
    obtain ⟨R⟩ := G.route_of_failed hs hc
    exact R.monotone F
  refine ⟨diamond_max F, fun hc => ?_, hk⟩
  by_cases hs : G.Subcubic
  · exact min_le_of_right_le (hk hs hc)
  unfold Subcubic at hs
  push Not at hs
  obtain ⟨v,hv⟩ := hs
  have h4 : 4 ≤ (G.rim {v}).card := by omega
  exact min_le_of_left_le (le_trans (by exact_mod_cast h4) (G.degree_le_tau F v))

end Carve.Graph
end

/-! Formula-independent extremal theorem. No prior formula for rectangular
matrix multiplication enters the proof. -/
noncomputable section
namespace Carve
open Carve.Model.Integral Finset

variable {F : Type*} [Field F] {r : ℝ}

lemma admissible_increasing {a b c t : ℝ} (ha : Admissible F a b c t) (ht : t ≤ r) :
    Admissible F a b c r := by
  intro ε hε
  obtain ⟨C,hC,cost⟩ := ha (r + ε - t) (by linarith)
  exact ⟨C,hC,by simpa only [add_sub_cancel] using cost⟩

lemma direct_bound {a b c : ℕ} (h : a + b + c ≤ r) :
    Admissible F a b c r := by
  intro ε he
  refine ⟨2,by positivity,fun n hn => ?_⟩
  rw [side_nat,side_nat,side_nat]
  refine ⟨_,naive_mm _ _ _,?_⟩
  rw [← Nat.mul_assoc, ← pow_add, ← pow_add, Nat.mul_comm]
  push_cast
  rw [← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (n : ℝ) by exact_mod_cast hn) (by push_cast; linarith)) (by positivity)

lemma at_exponent (F : Type*) [Field F] (a b c : ℕ)
    (hr : exponent F a b c ≤ r) : Admissible F a b c r := by
  intro ε hε
  have hne : {s : ℝ | Admissible F a b c s}.Nonempty :=
    ⟨_,direct_bound (a:=a) (b:=b) (c:=c) le_rfl⟩
  obtain ⟨t,ht,he⟩ := exists_lt_of_csInf_lt hne (show exponent F a b c < r + ε by linarith)
  obtain ⟨C,hC,cost⟩ := ht (r + ε - t) (by linarith)
  exact ⟨C,hC,by simpa only [add_sub_cancel] using cost⟩

lemma below_admissible {a b c : ℝ} (ha : Admissible F a b c r) (h0 : 0 ≤ r) :
    exponent F a b c ≤ r := by
  unfold exponent
  by_cases h : BddBelow {s : ℝ | Admissible F a b c s}
  · exact csInf_le h ha
  rw [Real.sInf_of_not_bddBelow h]; exact h0

namespace Graph
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] (G : Graph V E)

lemma step_fast {s t : Finset V} (hd : Disjoint s t)
    (ihs : G.Fast F s r) (iht : G.Fast F t r)
    (cost : Admissible F (G.rim s \ G.rim t).card (G.rim t \ G.rim s).card
      (G.rim s ∩ G.rim t).card r) : G.Fast F (s ∪ t) r := by
    intro ε hε
    obtain ⟨A,hA,fa⟩ := ihs ε hε
    obtain ⟨B,hB,fb⟩ := iht ε hε
    obtain ⟨C,hC,fc⟩ := cost ε hε
    refine ⟨A+B+C,by positivity,fun n hn => ?_⟩
    obtain ⟨a,Ta,ba,ha,hca⟩ := fa n hn
    obtain ⟨b,Tb,bb,hb,hcb⟩ := fb n hn
    obtain ⟨c,pc,hcc⟩ := fc n hn
    obtain ⟨U,bu,hu⟩ := replay bb (retain ba)
    have cs : ∀ d : F, algebraMap F _ d ∈ U :=
      fun d => retain bu (retain ba (Or.inl ⟨d,rfl⟩))
    obtain ⟨T,bc,hc⟩ := G.merge_cost MvPolynomial.X (fun _ => (⟨0,hn⟩ : Fin n))
      hd cs (fun q => retain bu (ha q)) (fun q => hu (hb q)) pc
    refine ⟨a+b+c,T,concatenate (concatenate ba bu) bc,hc,?_⟩
    push_cast
    rw [add_mul, add_mul]
    exact add_le_add (add_le_add hca hcb) hcc

lemma leaf_fast (F : Type*) [Field F] (r : ℝ) (v : V) : G.Fast F {v} r := by
  intro ε hε
  refine ⟨1,one_pos,fun n hn => ⟨0,_,.nil,fun q => ?_,by simp only [Nat.cast_zero]; positivity⟩⟩
  rw [table, inner_singleton, addOver_empty, raw, prod_singleton]
  exact Or.inr ⟨_,rfl⟩

variable [Fintype V]

lemma tau_nonnegative (F : Type*) [Field F] : 0 ≤ G.tau F :=
  le_csInf (G.admissibles_nonempty F) (fun _ h => h.1)

lemma tau_of_fast (h0 : 0 ≤ r) (hf : G.Fast F univ r) : G.tau F ≤ r := by
  apply csInf_le (show BddBelow {s : ℝ | 0 ≤ s ∧ G.Admits F s} from ⟨0,fun t ht => ht.1⟩)
  refine ⟨h0,?_⟩
  intro ε hε
  obtain ⟨C,hC,hcost⟩ := hf ε hε
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨m,T,ba,ht,cost⟩ := hcost n hn
  refine ⟨m,T,ba,?_,cost⟩
  rw [G.contraction_table (fun _ => ⟨0,hn⟩)]
  exact ht _

end Graph

lemma theta_fast (hr : 3 ≤ r) (h : Admissible F 2 1 1 r) : Theta.graph.Fast F univ r := by
  let G := Theta.graph
  have h02 : G.Fast F ({0} ∪ {2}) r := by
    refine G.step_fast (by decide) (G.leaf_fast F r 0) (G.leaf_fast F r 2) ?_
    convert h using 1 <;> norm_num [show (G.rim {0} \ G.rim {2}).card = 2 by decide,
      show (G.rim {2} \ G.rim {0}).card = 1 by decide,
      show (G.rim {0} ∩ G.rim {2}).card = 1 by decide]
  rw [show (univ : Finset (Fin 3)) = ({0} ∪ {2}) ∪ {1} by decide]
  refine G.step_fast (by decide) h02 (G.leaf_fast F r 1) ?_
  apply admissible_increasing (cubic_mm ?_) hr
  decide

variable (F)
theorem diamond_formula :
    Diamond.graph.tau F = max 3 (exponent F 2 1 1) := by
  refine le_antisymm ?_ (max_le (Diamond.route.ge_three F) ?_)
  · have upper := Theta.graph.tau_of_fast (show (0:ℝ) ≤ max 3 (exponent F 2 1 1) by
      exact le_trans (by norm_num : (0:ℝ) ≤ 3) (le_max_left ..))
      (theta_fast (le_max_left ..) (by
        simpa using at_exponent F 2 1 1
          (show exponent F (2:ℕ) (1:ℕ) (1:ℕ) ≤ max 3 (exponent F 2 1 1) by
            norm_num)))
    exact (Graph.universal F Diamond.carved
      (show Theta.graph.Route Theta.graph from {
        pole := Function.Embedding.refl _
        label := some
        reach := fun _ i hi => ⟨i,hi,rfl⟩
        connected := by
          intro i x y hx hy
          exact (show x = y from Option.some.inj (hx.trans hy.symm)) ▸ .refl
      })).trans upper
  · have ha := Diamond.graph.admissible_of_projects (a:=2) (b:=1) (c:=1) (d:=1)
      (by decide) (by simpa [Graph.ThetaTest] using Diamond.thetaTest F) (Diamond.graph.admits_tau F)
    apply below_admissible _ (Diamond.graph.tau_nonnegative F)
    simpa using ha

theorem k4_formula :
    exponent F 3 3 3 / 2 ≤ K4.graph.tau F := by
  have ha := K4.graph.admissible_of_projects (a:=3) (b:=3) (c:=3) (d:=2)
    (by decide) (K4.tetraTest F) (K4.graph.admits_tau F)
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  apply below_admissible _ (mul_nonneg (by norm_num) (K4.graph.tau_nonnegative F))
  simpa using ha

namespace Graph
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V] (G : Graph V E)

theorem gap_unconditional :
    (G.Carved 3 univ → G.tau F ≤ max 3 (exponent F 2 1 1)) ∧
    (¬G.Carved 3 univ → min 4 (exponent F 3 3 3 / 2) ≤ G.tau F) := by
  refine ⟨fun hc => (diamond_max F hc).trans_eq (diamond_formula F),fun hc => ?_⟩
  exact (min_le_min le_rfl (k4_formula F)).trans ((G.extremal F).2.1 hc)

theorem gap_two (upper : exponent F 2 1 1 = 25/8) (lower : exponent F 3 3 3 = 27/4) :
    (G.tau F ≤ 25/8 ↔ G.Carved 3 univ) ∧
    (G.tau F < 27/8 ↔ G.Carved 3 univ) ∧
    Diamond.graph.tau F = 25/8 := by
  have a := G.gap_unconditional F
  have b := diamond_formula F
  rw [upper,lower] at a
  rw [upper] at b
  norm_num at a b
  exact ⟨⟨fun h => by by_contra hc; have := a.2 hc; linarith, a.1⟩,
    ⟨fun h => by by_contra hc; have := a.2 hc; linarith, fun hc => by have := a.1 hc; linarith⟩, b⟩

end Graph
end Carve
end
