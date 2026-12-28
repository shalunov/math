import ArityEvents1636

/-! Uniform set graphs of Boolean-congruent rules, with no assumption
that an arbitrary tuple is the image of a standard tuple. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632 IU1633 IU1633.Names
open scoped Classical
variable {A J : Type} [CompleteBooleanAlgebra A]

theorem graph_name (D Y : Name A) (f : Name A → Name A)
    (typed : ∀ V x, obj V x ∈ obj V D → obj V (f x) ∈ obj V Y)
    (congr : ∀ x y, beq x y ≤ beq (f x) (f y)) :
    ∃ G : Name A, ∀ V, Arr (obj V G) (obj V D) (obj V Y) ∧
      ∀ x, obj V x ∈ obj V D → Edge (obj V G) (obj V x) (obj V (f x)) := by
  let g := listName (fun i : D.idx => pair (D.item i) (f (D.item i)))
  obtain ⟨G,hG⟩ := Local.cut (S := fun V z => z ∈ obj V g)
    (fun z => (SectionName.raw z).belongs (.raw g)) (prodName D Y)
  refine ⟨G,fun V => ?_⟩
  have edge (x) (hx : obj V x ∈ obj V D) : Edge (obj V G) (obj V x) (obj V (f x)) := by
    rw [Edge,hG,← prod_obj,pair_iff,opair_at]
    refine ⟨⟨hx,typed V x hx⟩,?_⟩
    rw [mem_obj,list_mem]
    refine V.up ?_ hx
    exact iSup_le fun i => le_iSup_of_le i
      (paired inf_le_right (inf_le_right.trans (congr x _)))
  refine ⟨⟨fun z hz => ?_,?_⟩,edge⟩
  · rw [prod_obj];exact ((hG V _).mp hz).1
  intro a ha
  obtain ⟨x,rfl⟩ := onto V a
  refine ⟨obj V (f x),⟨typed V x ha,edge x ha⟩,?_⟩
  rintro y ⟨_,he⟩
  obtain ⟨z,rfl⟩ := onto V y
  rw [Edge,hG,opair_at,mem_obj] at he
  have h := he.2
  rw [mem_obj,list_mem] at h
  refine (eq_obj V).mpr (V.up (iSup_le fun i => ?_) h)
  rw [canonicalPair_beq_eq]
  exact transN inf_le_right (revN (inf_le_left.trans (congr x _)))

theorem readTuple_congr (r : J → Name A) (x y : Name A) (j : J) :
    Agree (beq x y) (readTuple r x j) (readTuple r y j) := by
  have h (n : Name A) : Stable (fun G => mem n (over (omegaName A) G (r j))) := by
    simp only [over_eq]
    exact (Stable.const _).and (Stable.any (f := fun a G =>
      mem (pair (r j) a) G ⊓ mem n a) fun _ => (Stable.has _).and (Stable.const _))
  have he : beq x y ≤ beq (over (omegaName A) x (r j)) (over (omegaName A) y (r j)) :=
    ext_le (fun n => h n _ _) (fun n => (h n).move (revN inf_le_left) inf_le_right)
  exact fun _ => (Stable.has _).cut he

theorem operation_graph {I X : Name A} (r : J → Name A)
    (hx : ∀ V, FunctionSet (obj V X) (obj V I) (reals V))
    (hr : ∀ j V, obj V (r j) ∈ obj V I) (F : Hosts.Operation A J) :
    ∃ G : Name A, ∀ V, TupleMap (obj V I) (obj V X) (obj V G) ∧
      ∀ x, obj V x ∈ obj V X → Edge (obj V G) (obj V x) (R V (F.run (readTuple r x))) := by
  obtain ⟨G,hG⟩ := graph_name X (powerName (omegaName A))
    (fun x => real (F.run (readTuple r x)))
    (fun V x _ => by rw [← power_obj];exact (real_chart V).typed _)
    (fun x y => real_eq.mpr (F.congr _ _ _ (readTuple_congr r x y)))
  have ar (V) : Arr (obj V G) (obj V X) (reals V) := by
    rw [reals,naturals,basis,power_obj];exact (hG V).1
  refine ⟨G,fun V => ⟨⟨ar V,?code⟩,(hG V).2⟩⟩
  case code =>
    let S (W : Ultra A) (n : Obj W) := ∃ T,
      Cut (obj W X) T (fun t => BitAt (obj W G) t n) ∧ TupleBorel (obj W I) (obj W X) T
    refine Local.bits (S := S) ?_ ?_ V
    · intro n
      unfold S
      open SectionName in
        exact Local.ex fun t => ((raw X).cutting (raw t)
          (P := fun W a => BitAt (obj W G) a (obj W n))
          (fun a => (raw G).bit (raw a) (raw n))).and ((raw I).tuple_borel (raw X) (raw t))
    · intro n W
      obtain ⟨T,e,ht⟩ := borel_event r hx hr (F.borel n)
      refine ⟨obj W T,fun t => ?_,ht W⟩
      obtain ⟨a,rfl⟩ := onto W t
      rw [mem_obj,e,both,← mem_obj]
      refine and_congr_right fun ha => ?_
      dsimp only
      rw [bit_at_value (ar W) ((hG W).2 a ha)]
      exact (read_bit W _ _).symm
end IU.Model1636.Extension
