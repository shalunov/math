import IUMarkedSoleckiSmallUnionStock

namespace InvariantsUniversality.MarkedFreeze.Solecki
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section

def encodeSet (S : Set ℕ) : Cantor := fun i=>decide (i∈S)
@[simp] theorem support_encodeSet (S : Set ℕ) : support (encodeSet S)=S := by
  ext i
  simp [support,encodeSet]

theorem encode_support (a : Cantor) : encodeSet (support a)=a := by
  funext i
  cases h : a i <;> simp [encodeSet,support,h]

def tailCut (n : ℕ) (a : Cantor) : Cantor := fun i=>if i<n then false else a i
theorem tailCut_support (n : ℕ) (a : Cantor) : support (tailCut n a)=support a∩Ici n := by
  ext i
  by_cases h : i<n <;> simp [support,tailCut,h,not_le.mpr,not_lt.mp]

theorem tailCut_continuous (n : ℕ) : Continuous (tailCut n) := by
  apply continuous_pi
  intro i
  by_cases h : i<n
  · simpa [tailCut,h] using (continuous_const : Continuous (fun _ : Cantor=>false))
  · simpa [tailCut,h] using (continuous_apply i : Continuous (fun x : Cantor=>x i))

theorem project_continuous (S : Set ℕ) : Continuous (project S) :=
  continuous_pi fun i=>continuous_apply i.val

theorem small_mono {I : BorelNatIdeal} {A B : Set Cantor} (h : A⊆B) (hB : Small I B) :
    Small I A := by
  obtain ⟨S,hS,hM⟩ := hB
  exact ⟨S,hS,hM.mono (image_mono h)⟩

def togglePrefix {S : Set ℕ} {n : ℕ} (a : Fin n→Bool) : (S→Bool) ≃ₜ (S→Bool) where
  toFun x i := if h : i.val<n then if a ⟨i.val,h⟩ then ! (x i) else x i else x i
  invFun x i := if h : i.val<n then if a ⟨i.val,h⟩ then ! (x i) else x i else x i
  left_inv := by
    intro x
    funext i
    by_cases h : i.val<n
    · by_cases b : a ⟨i.val,h⟩ <;> simp [h,b]
    · simp [h]
  right_inv := by
    intro x
    funext i
    by_cases h : i.val<n
    · by_cases b : a ⟨i.val,h⟩ <;> simp [h,b]
    · simp [h]
  continuous_toFun := by
    apply continuous_pi
    intro i
    by_cases h : i.val<n
    · by_cases b : a ⟨i.val,h⟩
      · simpa [h,b,Function.comp_def] using
          (continuous_of_discreteTopology (f:=Bool.not)).comp (continuous_apply i)
      · simpa [h,b] using (continuous_apply i : Continuous (fun z : S→Bool=>z i))
    · simpa [h] using (continuous_apply i : Continuous (fun z : S→Bool=>z i))
  continuous_invFun := by
    apply continuous_pi
    intro i
    by_cases h : i.val<n
    · by_cases b : a ⟨i.val,h⟩
      · simpa [h,b,Function.comp_def] using
          (continuous_of_discreteTopology (f:=Bool.not)).comp (continuous_apply i)
      · simpa [h,b] using (continuous_apply i : Continuous (fun z : S→Bool=>z i))
    · simpa [h] using (continuous_apply i : Continuous (fun z : S→Bool=>z i))

theorem small_of_truncated {I : BorelNatIdeal} (n : ℕ) (A : Set Cantor)
    (h : Small I (tailCut n '' A)) : Small I A := by
  obtain ⟨S,hS,hM⟩ := h
  let Z := project S '' (tailCut n '' A)
  let W := ⋃ a : Fin n→Bool,(togglePrefix (S:=S) a) '' Z
  have hW : IsMeagre W := isMeagre_iUnion (fun a=>(togglePrefix (S:=S) a).isInducing.isMeagre_image hM)
  refine ⟨S,hS,hW.mono ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine mem_iUnion.mpr ⟨fun i=>x i.val,project S (tailCut n x),⟨tailCut n x,⟨x,hx,rfl⟩,rfl⟩,?_⟩
  funext i
  by_cases h : i.val<n
  · cases b : x i.val <;> simp [togglePrefix,project,tailCut,h,b]
  · simp [togglePrefix,project,tailCut,h]

def Hereditary (K : Set Cantor) : Prop :=
  ∀ ⦃x y : Cantor⦄,support x⊆support y → y∈K → x∈K

def Absorbs (I : BorelNatIdeal) (K : Set Cantor) : Prop :=
  ∀ S : Set ℕ,I.small S → ∃ n : ℕ,encodeSet (S∩Ici n)∈K

def BigCompact (I : BorelNatIdeal) (K : Set Cantor) : Prop :=
  IsCompact K ∧ Hereditary K ∧ Absorbs I K

theorem nonsmall_iff_absorbs (I : BorelNatIdeal) {K : Set Cantor}
    (cK : IsCompact K) (hK : Hereditary K) : ¬Small I K ↔ Absorbs I K := by
  constructor
  · intro h S hS
    let J := project S '' K
    have nc : ¬IsMeagre J := fun hM=>h ⟨S,hS,hM⟩
    have cJ : IsClosed J := (cK.image (project_continuous S)).isClosed
    have ne : (interior J).Nonempty := by
      by_contra hne
      exact nc ((cJ.isNowhereDense_iff.mpr (not_nonempty_iff_eq_empty.mp hne)).isMeagre)
    obtain ⟨v,hv⟩ := ne
    obtain ⟨F,V,oV,hV⟩ := isOpen_pi_iff.mp isOpen_interior v hv
    let n := F.sup (fun i : S=>i.val)+1
    let w (i : S) := if i.val<n then v i else true
    have hF : ∀ i∈F,i.val<n := fun i hi=>Nat.lt_succ_of_le (Finset.le_sup (f:=fun i : S=>i.val) hi)
    have hw : w∈(F : Set S).pi V := fun i hi=>by simpa [w,hF i hi] using (oV i hi).2
    have hwJ : w∈J := interior_subset (hV hw)
    obtain ⟨b,hb,hEq⟩ := hwJ
    refine ⟨n,hK ?_ hb⟩
    rw [support_encodeSet]
    rintro i ⟨hi,hn⟩
    have e : b i=w ⟨i,hi⟩ := congrFun hEq ⟨i,hi⟩
    exact e.trans (ite_eq_right (not_lt.mpr hn))
  · intro h
    rintro ⟨S,hS,hM⟩
    obtain ⟨n,hn⟩ := h S hS
    let F := (Finset.range n).preimage (Subtype.val : S→ℕ) Subtype.val_injective.injOn
    let V : Set (S→Bool) := (F : Set S).pi (fun _=>{false})
    have oV : IsOpen V := isOpen_set_pi F.finite_toSet fun _ _=>isOpen_discrete _
    have vV : V.Nonempty := ⟨fun _=>false,fun _ _=>mem_singleton _⟩
    apply not_isMeagre_of_isOpen oV vV (hM.mono ?_)
    intro w hw
    let x : Cantor := fun i=>if h : i∈S then w ⟨i,h⟩ else false
    have hX : support x⊆support (encodeSet (S∩Ici n)) := by
      rw [support_encodeSet]
      intro i hi
      by_cases hS' : i∈S
      · refine ⟨hS',?_⟩
        change n ≤ i
        apply not_lt.mp
        intro hlt
        have hf : (⟨i,hS'⟩ : S)∈F := Finset.mem_preimage.mpr (Finset.mem_range.mpr hlt)
        have he : w ⟨i,hS'⟩=false := hw ⟨i,hS'⟩ hf
        have he' : x i=false := (dite_eq_left hS').trans he
        exact Bool.false_ne_true (he'.symm.trans hi)
      · exact (Bool.false_ne_true ((dite_eq_right hS' : x i=false).symm.trans hi)).elim
    have hxK := hK hX hn
    exact ⟨x,hxK,funext fun i=>dite_eq_left i.property⟩

def hereditaryHull (A : Set Cantor) : Set Cantor := {x | ∃ y∈A,support x⊆support y}

theorem hereditaryHull_mono {A B : Set Cantor} (h : A⊆B) : hereditaryHull A⊆hereditaryHull B :=
  fun _ ⟨y,hy,hxy⟩=>⟨y,h hy,hxy⟩

theorem subset_hereditaryHull (A : Set Cantor) : A⊆hereditaryHull A :=
  fun x hx=>⟨x,hx,Subset.rfl⟩

theorem hereditary_hereditaryHull (A : Set Cantor) : Hereditary (hereditaryHull A) :=
  by
    intro x y hxy hY
    obtain ⟨z,hz,hyz⟩ := hY
    exact ⟨z,hz,hxy.trans hyz⟩

theorem closure_hereditary {K : Set Cantor} (hK : Hereditary K) : Hereditary (closure K) := by
  intro x y hx hy
  let f (a : Cantor) (i : ℕ) := x i && a i
  have hf : Continuous f := continuous_pi fun i=>
    (continuous_of_discreteTopology (f:=fun b : Bool=>x i && b)).comp (continuous_apply i)
  have hm : f '' K⊆K := by
    rintro _ ⟨a,ha,rfl⟩
    refine hK (show support (f a)⊆support a from ?_) ha
    intro i hi
    exact (Bool.and_eq_true_iff.mp hi).2
  have he : f y=x := by
    funext i
    by_cases h : x i=true
    · have hy' := hx h
      simpa [f,h] using (show y i=true from hy')
    · have he : x i=false := Bool.eq_false_iff.mpr h
      simp [f,he]
  exact he ▸ closure_mono hm (image_closure_subset_closure_image hf (mem_image_of_mem f hy))

end
end InvariantsUniversality.MarkedFreeze.Solecki

#print axioms InvariantsUniversality.MarkedFreeze.Solecki.small_of_truncated
#print axioms InvariantsUniversality.MarkedFreeze.Solecki.nonsmall_iff_absorbs
#print axioms InvariantsUniversality.MarkedFreeze.Solecki.closure_hereditary
