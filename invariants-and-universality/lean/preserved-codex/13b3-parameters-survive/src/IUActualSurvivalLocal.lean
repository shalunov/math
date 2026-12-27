import IUActualSurvivalTerms
import IUActualSurvivalBridge

/-!
# Comparing genuine bounded relative cuts in a transitive universe

The local criterion uses only the set-sized levels indexed by the proposed
points. For comparison we require only transitivity and the availability
of numeral, syntax and tuple codes in the ambient universe.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark CutTemplate Inside
open Silver (Align tuple)
open Inner (Invariant)
universe u

variable {θ a b : Ordinal.{u}} {C : ZFSet.{u} → Prop} {M D E P : ZFSet.{u}} {n : ℕ}

def Local (θ : Ordinal.{u}) (C : ZFSet.{u} → Prop) (P : ZFSet.{u}) : Prop :=
  (∀ x, C x → ∃ c < θ, x = c.toZFSet) ∧
  (∀ i < θ, ∃ j < θ, i < j ∧ C j.toZFSet) ∧
  ∀ c d : Ordinal.{u}, C c.toZFSet → C d.toZFSet → c ≤ d →
    Elementary P (levels P c) P (levels P d) ∧ Invariant P (levels P d) (levels P c) C

theorem point_lt (sup : ∀ x, C x → ∃ i < θ, x = i.toZFSet) (p : C a.toZFSet) : a < θ := by
  obtain ⟨i,hi,e⟩ := sup _ p
  exact (Ordinal.toZFSet_injective e).symm ▸ hi

theorem local_iff (lim : Order.IsSuccLimit θ) (C : ZFSet.{u} → Prop) (P : ZFSet.{u}) :
    Local θ C P ↔ Points θ P C := by
  constructor
  · rintro ⟨sup,cof,h⟩
    let J := {i : Ordinal.{u} // C i.toZFSet}
    let L (i : J) := levels P i.val
    have sub (i : J) : L i ⊆ levels P θ := observed.monotone P (point_lt sup i.prop).le
    have mono (i j : J) (l : i ≤ j) : L i ⊆ L j := observed.monotone P l
    have cov (x) (hx : x ∈ levels P θ) : ∃ i : J, x ∈ L i := by
      obtain ⟨a,ha,t⟩ := (observed.limit_iff P lim x).mp hx
      obtain ⟨b,_,lt,p⟩ := cof a ha
      exact ⟨⟨b,p⟩,observed.monotone P lt.le t⟩
    have el (i : J) : Elementary P (L i) P (levels P θ) := by
      refine ⟨sub i,fun _ φ v => chain_elementary L sub cov mono ?_ i φ v⟩
      intro j k le m ψ w
      exact (h _ _ j.prop k.prop le).1.choose_spec ψ w
    refine ⟨sup,cof,fun c hc => ⟨el ⟨c,hc⟩,?_⟩⟩
    intro l φ v w pat
    choose i hi using fun j => cov _ (v j).prop
    choose k hk using fun j => cov _ (w j).prop
    let a : J := ⟨c,hc⟩
    let S := insert a (Finset.univ.image i ∪ Finset.univ.image k)
    let b := S.max' (Finset.insert_nonempty _ _)
    have ab : a ≤ b := S.le_max' a (Finset.mem_insert_self _ _)
    have ib (j) : i j ≤ b := S.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    have kb (j) : k j ≤ b := S.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    let v' (j) : L b := ⟨(v j).val,mono _ _ (ib j) (hi j)⟩
    let w' (j) : L b := ⟨(w j).val,mono _ _ (kb j) (hk j)⟩
    exact ((el b).choose_spec φ v').trans (((h c b.val hc b.prop ab).2 φ v' w' pat).trans
      ((el b).choose_spec φ w').symm)
  · rintro ⟨sup,cof,h⟩
    refine ⟨sup,cof,fun c d hc hd le => ?_⟩
    have e := (h d hd).1
    have s := observed.monotone P le
    refine ⟨⟨s,fun _ φ v => (e.choose_spec φ (inclusion s ∘ v)).symm.trans
      ((h c hc).1.choose_spec φ v)⟩,?_⟩
    intro l φ v w pat
    exact (e.choose_spec φ v).symm.trans
      (((h c hc).2 φ (inclusion e.choose ∘ v) (inclusion e.choose ∘ w) pat).trans
        (e.choose_spec φ w))

/-- A true test includes the actual formula and valuation at exactly
the proposed arity. Tests reject malformed syntax and graph codes. -/
def Test (P D n code g : ZFSet.{u}) : Prop :=
  ∃ (m : ℕ) (φ : language.Formula (Fin m)) (v : Fin m → ↥D),
    n = numeral m ∧ code = syntaxCode φ ∧ g = argumentGraph (fun i => (v i).val) ∧
      @Formula.Realize language _ (structureOn P D) _ φ v

def Paired (M : ZFSet.{u}) (C : ZFSet.{u} → Prop) (D g h : ZFSet.{u}) : Prop :=
  (∀ t : Fin 3 → ↥M, ZFSet.pair (t 0).val (t 1).val ∈ g →
    ZFSet.pair (t 0).val (t 2).val ∈ h →
    ((t 1).val ∈ D ∧ (t 2).val = (t 1).val) ∨
    ((t 1).val ∉ D ∧ (t 2).val ∉ D ∧ C (t 1).val ∧ C (t 2).val)) ∧
  ∀ t : Fin 6 → ↥M, ZFSet.pair (t 0).val (t 1).val ∈ g →
    ZFSet.pair (t 0).val (t 2).val ∈ h → ZFSet.pair (t 3).val (t 4).val ∈ g →
    ZFSet.pair (t 3).val (t 5).val ∈ h → (t 1).val ∉ D → (t 4).val ∉ D →
    ((t 1).val ∈ (t 4).val ↔ (t 2).val ∈ (t 5).val)

/-- A tuple guard is a true test with any formula at the given arity.
The tautology supplies one for every actual tuple, including the empty tuple. -/
def Compare (M : ZFSet.{u}) (C : ZFSet.{u} → Prop) (P D E : ZFSet.{u}) : Prop :=
  ∀ t : Fin 4 → ↥M,
    ((∀ i x : M, ZFSet.pair i.val x.val ∈ (t 2).val → x.val ∈ D) →
      (Test P E (t 0).val (t 1).val (t 2).val ↔ Test P D (t 0).val (t 1).val (t 2).val)) ∧
    ((∃ f : M, Test P E (t 0).val f.val (t 2).val) →
      (∃ f : M, Test P E (t 0).val f.val (t 3).val) → Paired M C D (t 2).val (t 3).val →
      (Test P E (t 0).val (t 1).val (t 2).val ↔ Test P E (t 0).val (t 1).val (t 3).val))

theorem test_iff (P : ZFSet.{u}) (φ : language.Formula (Fin n)) (v : Fin n → ↥D) :
    Test P D (numeral n) (syntaxCode φ) (tuple v) ↔
      @Formula.Realize language _ (structureOn P D) _ φ v := by
  constructor
  · rintro ⟨m,ψ,w,nm,e,h,r⟩
    obtain rfl := numeral_injective nm
    obtain rfl := syntaxCode_injective e
    have eq : v = w := funext fun i =>
      Subtype.ext (congrFun (argumentGraph_injective h) i)
    exact eq.symm ▸ r
  · exact fun r => ⟨n,φ,v,rfl,rfl,rfl,r⟩

theorem Inner.World.argument_mem (W : Inner.World.{u}) (hd : D ∈ W.X) (v : Fin n → ↥D) :
    tuple v ∈ W.X := by
  have eq : tuple v = Relative.Internal.tuple id v := by
    apply ZFSet.ext
    intro z
    rw [tuple,argumentGraph,Relative.Internal.tuple,mem_graph,mem_graph]
    exact ⟨fun ⟨j,h⟩ => ⟨j.down,h⟩,fun ⟨j,h⟩ => ⟨⟨j⟩,h⟩⟩
  rw [eq]
  exact W.tuple_mem hd id W.num v

theorem paired_iff (tr : M.IsTransitive) (nums : ∀ i, numeral i ∈ M)
    (he : E ∈ M) (v w : Fin n → ↥E) :
    Paired M C D (tuple v) (tuple w) ↔ Align C D (Subtype.val ∘ v) (Subtype.val ∘ w) := by
  let x (j : Fin n) : M := ⟨_,tr.mem_trans (v j).prop he⟩
  let y (j : Fin n) : M := ⟨_,tr.mem_trans (w j).prop he⟩
  let k (j : Fin n) : M := ⟨_,nums j.val⟩
  have g (j) : ZFSet.pair (k j).val (x j).val ∈ tuple v := (mem_argumentGraph j _).mpr rfl
  have h (j) : ZFSet.pair (k j).val (y j).val ∈ tuple w := (mem_argumentGraph j _).mpr rfl
  have read {i a b} (ha : ZFSet.pair i a ∈ tuple v) (hb : ZFSet.pair i b ∈ tuple w) :
      ∃ j, a = (v j).val ∧ b = (w j).val := by
    obtain ⟨j,rfl,rfl⟩ := pair_mem_graph.mp ha
    exact ⟨j.down,rfl,(mem_argumentGraph j.down _).mp hb⟩
  constructor
  · rintro ⟨one,two⟩
    exact ⟨fun j => one ![k j,x j,y j] (g j) (h j),
      fun i j => two ![k i,x i,y i,k j,x j,y j] (g i) (h i) (g j) (h j)⟩
  · rintro ⟨one,two⟩
    constructor
    · intro t hu hv
      obtain ⟨i,hi,hj⟩ := read hu hv
      rw [hi,hj]
      exact one i
    · intro t hu hv hr hs
      obtain ⟨i,hi,hj⟩ := read hu hv
      obtain ⟨j,hk,hl⟩ := read hr hs
      rw [hi,hj,hk,hl]
      exact two i j

variable (tr : M.IsTransitive) (nums : ∀ i, numeral i ∈ M)
  (codes : ∀ {l : ℕ} (φ : language.Formula (Fin l)), syntaxCode φ ∈ M)
  (tuples : ∀ {d : ZFSet.{u}} {l : ℕ}, d ∈ M → ∀ v : Fin l → ↥d, tuple v ∈ M)
include tr nums codes tuples

theorem compare_iff (hd : D ∈ M) (he : E ∈ M) (s : D ⊆ E) :
    Compare M C P D E ↔ Elementary P D P E ∧ Invariant P E D C := by
  constructor
  · intro r
    have read {l : ℕ} (φ : language.Formula (Fin l)) (v w : M) :=
      r ![⟨_,nums l⟩,⟨_,codes φ⟩,v,w]
    have guard {l : ℕ} (v : Fin l → ↥E) : ∃ f : M, Test P E (numeral l) f.val (tuple v) := by
      let ψ : language.Formula (Fin l) := ⊤
      refine ⟨⟨_,codes ψ⟩,(test_iff _ ψ v).mpr ?_⟩
      let := structureOn P E
      simp [ψ]
    refine ⟨⟨s,?_⟩,?_⟩
    · intro l φ v
      rw [← test_iff P φ (inclusion s ∘ v),← test_iff P φ v]
      refine (read φ ⟨_,tuples hd v⟩ ⟨_,hd⟩).1 ?_
      intro i x h
      obtain ⟨j,_,hx⟩ := pair_mem_graph.mp h
      exact hx ▸ (v j.down).prop
    · intro l φ v w h
      rw [← test_iff P φ v,← test_iff P φ w]
      exact (read φ ⟨_,tuples he v⟩ ⟨_,tuples he w⟩).2
        (guard v) (guard w) ((paired_iff tr nums he v w).mpr h)
  · rintro ⟨el,tail⟩ t
    constructor
    · intro h
      constructor
      · rintro ⟨l,φ,v,h0,h1,h2,ok⟩
        have before (i : Fin l) : (v i).val ∈ D := by
          apply h ⟨_,nums i.val⟩ ⟨_,tr.mem_trans (v i).prop he⟩
          rw [h2]
          exact (mem_argumentGraph i _).mpr rfl
        let u : Fin l → ↥D := fun i => ⟨_,before i⟩
        exact ⟨l,φ,u,h0,h1,h2,(el.choose_spec φ u).mp ok⟩
      · rintro ⟨l,φ,v,h0,h1,h2,ok⟩
        exact ⟨l,φ,inclusion s ∘ v,h0,h1,h2,(el.choose_spec φ v).mpr ok⟩
    · rintro ⟨_,l,_,v,h0,_,hv,_⟩ ⟨_,k,_,w,hk,_,hw,_⟩ pair
      obtain rfl := numeral_injective (h0.symm.trans hk)
      rw [hv,hw] at pair ⊢
      have al := (paired_iff tr nums he v w).mp pair
      have atCode (φ : language.Formula (Fin l)) (hc : (t 1).val = syntaxCode φ) :
          Test P E (t 0).val (t 1).val (tuple v) ↔
            Test P E (t 0).val (t 1).val (tuple w) := by
        rw [h0,hc,test_iff,test_iff]
        exact tail φ v w al
      constructor
      · intro ok
        have keep := ok
        obtain ⟨m,φ,_,hm,hc,_⟩ := ok
        obtain rfl := numeral_injective (h0.symm.trans hm)
        exact (atCode φ hc).mp keep
      · intro ok
        have keep := ok
        obtain ⟨m,φ,_,hm,hc,_⟩ := ok
        obtain rfl := numeral_injective (h0.symm.trans hm)
        exact (atCode φ hc).mpr keep

/-- It suffices to compare the bounded cuts in M. Neither a code for the
class C nor a code for the union of the cuts is a parameter of a test. -/
theorem local_compare_iff (st : Stages M θ P) (lim : Order.IsSuccLimit θ) :
    ((∀ x, C x → ∃ c < θ, x = c.toZFSet) ∧
      (∀ i < θ, ∃ j < θ, i < j ∧ C j.toZFSet) ∧
      ∀ c d : Ordinal.{u}, C c.toZFSet → C d.toZFSet → c ≤ d →
        Compare M C P (levels P c) (levels P d)) ↔ Points θ P C := by
  rw [← local_iff lim]
  refine and_congr_right fun sup => and_congr_right fun _ => ?_
  exact forall_congr' fun c => forall_congr' fun d =>
    forall_congr' fun hc => forall_congr' fun hd => forall_congr' fun le =>
      compare_iff tr nums codes tuples (st c (point_lt sup hc)) (st d (point_lt sup hd))
        (observed.monotone P le)

end IU.CardinalFoundation.Survival
