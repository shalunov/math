import IUPrimeExtensionClosedWalk

open Set Function MeasureTheory Topology
open scoped Classical
namespace InvariantsUniversality.PrimeExtension

namespace ClosedEdgePresentation
variable {E : Cantor → Cantor → Prop} (P : ClosedEdgePresentation E)

def tapeHull (n : ℕ) : Set PrimeWitnessTape :=
  {z | ∃ w∈P.edges,w ∈ PiNat.cylinder z n}

theorem tapeHull_closed (n : ℕ) : IsClosed (P.tapeHull n) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  refine ⟨PiNat.cylinder z n,?_,PiNat.isOpen_cylinder (fun _ : ℕ => Bool×Bool×ℕ) _ _,PiNat.self_mem_cylinder _ _⟩
  intro t ht h
  obtain ⟨w,hw,hwt⟩ := h
  exact hz ⟨w,hw,(PiNat.mem_cylinder_iff_eq.mp ht) ▸ hwt⟩

theorem tapeHull_mono {n m : ℕ} (h : n ≤ m) : P.tapeHull m ⊆ P.tapeHull n :=
  fun _ ⟨w,hw,hw'⟩ => ⟨w,hw,PiNat.cylinder_anti _ h hw'⟩

theorem mem_edges_of_all_hulls {z : PrimeWitnessTape} (h : ∀ n,z ∈ P.tapeHull n) :
    z ∈ P.edges := by
  by_contra hn
  obtain ⟨_,⟨t,n,rfl⟩,hz,hd⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool×Bool×ℕ)).exists_subset_of_mem_open
      (show z ∈ P.edgesᶜ from hn) P.closed.isOpen_compl
  obtain ⟨w,hw,hwt⟩ := h n
  have eq := PiNat.mem_cylinder_iff_eq.mp hz
  exact (hd (eq ▸ hwt)) hw

def paddedTape (n : ℕ) (z : PrimeWitnessTape) : PrimeWitnessTape :=
  fun i => if i < n then z i else (false,false,0)

theorem paddedTape_X (n : ℕ) (z : PrimeWitnessTape) :
    wordRead n (tapeX (paddedTape n z)) = wordRead n (tapeX z) := by
  funext i
  simp [wordRead,tapeX,paddedTape,i.isLt]

theorem paddedTape_Y (n : ℕ) (z : PrimeWitnessTape) :
    wordRead n (tapeY (paddedTape n z)) = wordRead n (tapeY z) := by
  funext i
  simp [wordRead,tapeY,paddedTape,i.isLt]

theorem paddedTape_hull (n : ℕ) {z : PrimeWitnessTape} (h : z ∈ P.edges) :
    paddedTape n z ∈ P.tapeHull n :=
  ⟨z,h,fun i hi=>by simp [paddedTape,hi]⟩

def boundedTapes (s : PrimeDelay) : Set PrimeWitnessTape :=
  {z | ∀ i,tapeWitness z i ≤ s (i+1)}

theorem boundedTapes_compact (s : PrimeDelay) : IsCompact (boundedTapes s) := by
  let V (i : ℕ) := (univ : Set Bool) ×ˢ ((univ : Set Bool) ×ˢ Set.Iic (s (i+1)))
  have hV (i : ℕ) : IsCompact (V i) :=
    isCompact_univ.prod (isCompact_univ.prod (Set.finite_le_nat _).isCompact)
  convert isCompact_pi_infinite hV using 1
  ext z
  simp [boundedTapes,tapeWitness,V]

def pathWindow (m : ℕ) (x y : Cantor) (n : ℕ) : Set (Fin (m+1) → PrimeWitnessTape) :=
  {z | wordRead n (tapeX (z 0))=wordRead n x ∧ wordRead n (tapeY (z (Fin.last m)))=wordRead n y ∧
    (∀ i : Fin m,wordRead n (tapeY (z i.castSucc))=wordRead n (tapeX (z i.succ))) ∧
    ∀ i,z i∈P.tapeHull n}

theorem pathWindow_closed (m : ℕ) (x y : Cantor) (n : ℕ) :
    IsClosed (P.pathWindow m x y n) := by
  have hX (i : Fin (m+1)) : Continuous (fun z : Fin (m+1) → PrimeWitnessTape =>
      wordRead n (tapeX (z i))) :=
    (continuous_wordRead n).comp (continuous_tapeX.comp (continuous_apply i))
  have hY (i : Fin (m+1)) : Continuous (fun z : Fin (m+1) → PrimeWitnessTape =>
      wordRead n (tapeY (z i))) :=
    (continuous_wordRead n).comp (continuous_tapeY.comp (continuous_apply i))
  have h₁ := isClosed_eq (hX 0) (continuous_const (y:=wordRead n x))
  have h₂ := isClosed_eq (hY (Fin.last m)) (continuous_const (y:=wordRead n y))
  have h₃ := isClosed_iInter (fun i : Fin m => isClosed_eq (hY i.castSucc) (hX i.succ))
  have h₄ := isClosed_iInter (fun i : Fin (m+1) => (P.tapeHull_closed n).preimage
    (continuous_apply i))
  have eq : P.pathWindow m x y n =
      {z | wordRead n (tapeX (z 0))=wordRead n x} ∩
      ({z | wordRead n (tapeY (z (Fin.last m)))=wordRead n y} ∩
      ((⋂ i : Fin m,{z | wordRead n (tapeY (z i.castSucc))=wordRead n (tapeX (z i.succ))}) ∩
       ⋂ i : Fin (m+1),{z | z i∈P.tapeHull n})) := by ext z; simp [pathWindow]
  rw [eq]
  exact h₁.inter (h₂.inter (h₃.inter h₄))

theorem pathWindow_decreasing (m : ℕ) (x y : Cantor) (n : ℕ) :
    P.pathWindow m x y (n+1) ⊆ P.pathWindow m x y n := by
  have r {a b : Cantor} (h : wordRead (n+1) a = wordRead (n+1) b) :
      wordRead n a = wordRead n b := by
    funext i
    exact congrFun h (Fin.castSucc i)
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨r h₁,r h₂,fun i=>r (h₃ i),fun i=>P.tapeHull_mono (Nat.le_succ _) (h₄ i)⟩

def budgetLevel (s : PrimeDelay) (n : ℕ) : PrimeBudget n := fun i => s i

theorem pathWindow_nonempty_of_walk {s : PrimeDelay} {m n : ℕ} {x y : Cantor}
    (h : exactWalk (P.shortEdge n (budgetLevel s n)) (m+1) (wordRead n x) (wordRead n y)) :
    ({z : Fin (m+1) → PrimeWitnessTape | ∀ i,z i ∈ boundedTapes s} ∩ P.pathWindow m x y n).Nonempty := by
  obtain ⟨steps,hx,hy,hstep⟩ := h
  have hz (i : Fin (m+1)) := hstep i.val i.isLt
  choose z hz hL hR hB using hz
  let q : Fin (m+1)→PrimeWitnessTape := fun i => paddedTape n (z i)
  refine ⟨q,?_,?_⟩
  · intro i k
    change tapeWitness (paddedTape n (z i)) k ≤ s (k+1)
    by_cases h : k<n
    · have hh := hB i ⟨k,h⟩
      simpa [tapeWitness,paddedTape,h,budgetLevel] using hh
    · simp [tapeWitness,paddedTape,h]
  · refine ⟨?_,?_,?_,fun i => P.paddedTape_hull n (hz i)⟩
    · exact (paddedTape_X n _).trans ((hL 0).trans hx)
    · exact (paddedTape_Y n _).trans ((hR (Fin.last m)).trans hy)
    · intro i
      rw [show q i.castSucc = paddedTape n (z i.castSucc) from rfl,
        show q i.succ = paddedTape n (z i.succ) from rfl,paddedTape_Y,paddedTape_X,hR,hL]
      rfl

theorem all_bounded_walks_give_relation
    (hrefl : ∀ x,E x x) (htrans : ∀ x y z,E x y → E y z → E x z)
    {s : PrimeDelay} {x y : Cantor}
    (h : ∀ n,exactWalk (P.shortEdge n (budgetLevel s n)) (s 0) (wordRead n x) (wordRead n y)) :
    E x y := by
  cases hs : s 0 with
  | zero =>
    have e : x=y := ext_wordRead (fun n=>exactWalk_zero_eq (hs ▸ h n))
    rw [e]
    exact hrefl y
  | succ m =>
    let W := {z : Fin (m+1) → PrimeWitnessTape | ∀ i,z i ∈ boundedTapes s}
    have hW : IsCompact W := isCompact_pi_infinite (fun _=>boundedTapes_compact s)
    let V (n : ℕ) := W ∩ P.pathWindow m x y n
    have hv (n : ℕ) : IsClosed (V n) :=
      hW.isClosed.inter (P.pathWindow_closed m x y n)
    have hne (n : ℕ) : (V n).Nonempty := P.pathWindow_nonempty_of_walk (hs ▸ h n)
    obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed V
      (fun n=>inter_subset_inter subset_rfl (P.pathWindow_decreasing m x y n)) hne
      (hW.inter_right (P.pathWindow_closed m x y 0)) hv
    have ok (n : ℕ) := (mem_iInter.mp hz n).2
    have left : tapeX (z 0) = x := ext_wordRead (fun n=>(ok n).1)
    have right : tapeY (z (Fin.last m)) = y := ext_wordRead (fun n=>(ok n).2.1)
    have join (i : Fin m) : tapeY (z i.castSucc) = tapeX (z i.succ) :=
      ext_wordRead (fun n=>(ok n).2.2.1 i)
    have e (i : Fin (m+1)) : E (tapeX (z i)) (tapeY (z i)) := by
      apply (P.represents _ _).mpr
      exact ⟨tapeWitness _,P.mem_edges_of_all_hulls (fun n=>(ok n).2.2.2 i)⟩
    have reaches (j : ℕ) (hj : j < m+1) : E x (tapeY (z ⟨j,hj⟩)) := by
      induction j with
      | zero => simpa [← left] using e 0
      | succ j ih =>
        have hj' : j<m := by omega
        let k : Fin m := ⟨j,hj'⟩
        exact htrans _ _ _ (ih (by omega)) ((join k).symm ▸ e k.succ)
    rw [← right]
    exact reaches m (Nat.lt_succ_self _)

end ClosedEdgePresentation
end InvariantsUniversality.PrimeExtension
