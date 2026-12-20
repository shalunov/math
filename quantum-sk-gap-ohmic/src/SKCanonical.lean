module
public import SKPositions

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
open Matrix

def mergeTerms (t u : HistoryTerm n) : HistoryTerm n :=
  ⟨t.transverse+u.transverse,t.phase*u.phase,t.edges++u.edges,t.op*u.op⟩

def adjTerm (t : HistoryTerm n) : HistoryTerm n :=
  ⟨t.transverse,star t.phase,t.edges,star t.op⟩

def edgeKids (t : HistoryTerm n) (e : Pair n) : List (HistoryTerm n) :=
  [⟨t.transverse,-t.phase,e::t.edges,zz e*t.op⟩,⟨t.transverse,t.phase,e::t.edges,t.op*zz e⟩]

def siteKids (t : HistoryTerm n) (i : Fin n) : List (HistoryTerm n) :=
  [⟨t.transverse+1,-t.phase,t.edges,X i*t.op⟩,⟨t.transverse+1,t.phase,t.edges,t.op*X i⟩]

def children (S : Finset (Fin n)) (t : HistoryTerm n) :=
  (incident (reached S t.edges)).toList.flatMap (edgeKids t) ++
    (reached S t.edges).toList.flatMap (siteKids t)

def crossTerms (xs ys : List (HistoryTerm n)) :=
  xs.flatMap fun t => ys.map (mergeTerms t)

/-- A fixed expansion with both commutator orders retained even if they cancel. -/
noncomputable def historiesOf : Word S → List (HistoryTerm n)
  | .base A _ => [⟨0,1,[],A⟩]
  | .mul a b => crossTerms (historiesOf a) (historiesOf b)
  | .adj a => (historiesOf a).map adjTerm
  | .ad a => (historiesOf a).flatMap (children S)

theorem pos_cross {M : Type} [AddCommMonoid M] (xs ys : List (HistoryTerm n))
    (f : HistoryTerm n → M) : positions (crossTerms xs ys) f =
      positions xs (fun t => positions ys (fun u => f (mergeTerms t u))) := by
  simp only [crossTerms,pos_flat,pos_map]

theorem pos_children {M : Type} [AddCommMonoid M] (t : HistoryTerm n)
    (f : HistoryTerm n → M) : positions (children S t) f =
      (∑ e ∈ incident (reached S t.edges), positions (edgeKids t e) f) +
        ∑ i ∈ reached S t.edges, positions (siteKids t i) f := by
  rw [children,pos_append,pos_flat,pos_flat,pos_fin,pos_fin]

theorem term_product (Γ : ℝ) (J : Bonds n) (t u : HistoryTerm n) :
    termValue Γ J (mergeTerms t u) = termValue Γ J t * termValue Γ J u := by
  simp only [mergeTerms,termValue,pauliTerm,bare,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    monom_append,List.length_append,pow_add]
  congr 1
  ring

theorem term_adj (Γ : ℝ) (J : Bonds n) (t : HistoryTerm n) :
    termValue Γ J (adjTerm t) = star (termValue Γ J t) := by
  symm
  unfold adjTerm termValue
  rw [pauliTerm,star_smul,star_mul,monom_star,pauliTerm,bare,bare,star_mul,star_mul,
    star_pow,star_pow,star_inv₀,Complex.star_def,Complex.conj_ofReal,Complex.conj_ofReal]
  congr 1
  ring

variable {k l : ℕ} {t u : HistoryTerm n}

theorem verify_merge (h : verifiedTerm S k t) (g : verifiedTerm S l u) :
    verifiedTerm S (k+l) (mergeTerms t u) := by
  rcases h with ⟨a,b,c,d⟩
  rcases g with ⟨p,q,r,s⟩
  simp only [mergeTerms,verifiedTerm,List.length_append]
  exact ⟨by omega,by rw [norm_mul,b,q,mul_one],root_append c r,
    .mul (support_mono (reach_append S _ _).1 d) (support_mono (reach_append S _ _).2 s)⟩

theorem verify_children (h : verifiedTerm S k t) (m : u ∈ children S t) :
    verifiedTerm S (k+1) u := by
  rcases h with ⟨a,b,c,d⟩
  rcases List.mem_append.mp m with m|m
  · obtain ⟨e,he,hu⟩ := List.mem_flatMap.mp m
    obtain ⟨r,v,w⟩ := branch_bond c d (mem_toList.mp he)
    simp only [edgeKids,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl
    · exact ⟨by change t.transverse+(e::t.edges).length=k+1;rw [List.length_cons];omega,by simp [b],r,v⟩
    · exact ⟨by change t.transverse+(e::t.edges).length=k+1;rw [List.length_cons];omega,b,r,w⟩
  · obtain ⟨i,hi,hu⟩ := List.mem_flatMap.mp m
    obtain ⟨v,w⟩ := branch_x d (mem_toList.mp hi)
    simp only [siteKids,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl
    · exact ⟨by change t.transverse+1+t.edges.length=k+1;omega,by simp [b],c,v⟩
    · exact ⟨by change t.transverse+1+t.edges.length=k+1;omega,b,c,w⟩

-- REPORTS
end SK
end
end
#check SK.pos_cross
#print axioms SK.pos_cross
#check SK.pos_children
#print axioms SK.pos_children
#check SK.term_product
#print axioms SK.term_product
#check SK.term_adj
#print axioms SK.term_adj
#check SK.verify_merge
#print axioms SK.verify_merge
#check SK.verify_children
#print axioms SK.verify_children
