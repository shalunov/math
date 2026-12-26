import IU1083CleanGraph

/-! Cohen preservation and ordinary Borel agreement in the actual
valuation extensions, independently of random forcing specialization. -/
noncomputable section
namespace IU1083.FO
open IU1082 IUActualGroundForcing ZFSet
open InvariantsUniversality.JPCube (Cantor)

theorem Clean.move : ∀ᶠ M in finiteZFC, ∀ B : Base M, MoveClosure B.P := by
  filter_upwards [basic,solve,graph_dom] with M t s d B E he a ha
  obtain ⟨F,hf,r,b,_,k⟩ := s B E he a ha
  obtain ⟨X,hx,j⟩ := d F hf
  refine ⟨X,hx,F,hf,(j a).mpr ⟨_,k⟩,?_,fun x h => (j x).mp h,?_⟩
  · intro x h u p e
    obtain ⟨y,l⟩ := (j x).mp h
    have v := t.trans.mem_trans h hx
    obtain ⟨w,_,i⟩ := (r x v y (components t.trans hf l).2 l).1 u
      (components t.trans v e).1 ⟨p.val,p.property,e⟩
    exact (j u).mpr ⟨_,i⟩
  · intro x h y l z
    have v := t.trans.mem_trans h hx
    have w := (components t.trans hf l).2
    have e := (r x v y w l).2 z
    constructor
    · intro hz
      obtain ⟨u,_,p,hp,d,_,q,_,j⟩ := (e (t.trans.mem_trans hz w)).mp hz
      exact ⟨u,⟨p,hp⟩,d,q,j⟩
    · rintro ⟨u,p,m,q,i,j,k,rfl⟩
      have hm := (components t.trans hf j).2
      have hq := (components t.trans he k).2
      exact (e (t.pair hm hq)).mpr
        ⟨u,(components t.trans v i).1,p.val,p.property,m,hm,q,hq,i,j,k,rfl⟩

theorem Clean.tags : ∀ᶠ M in finiteZFC, ∀ B : Base M, tagGraph B.P id ∈ M := by
  filter_upwards [(Represented.equal (n := 2) 0 1).pairs] with M s B
  have eq : tagGraph B.P id = pairSep (fun x y => x = y) words words := by
    apply ZFSet.ext
    intro z
    rw [tagGraph,mem_range,mem_pairSep]
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,p.property,_,p.property,rfl,rfl⟩
    · rintro ⟨x,hx,y,_,rfl,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  rw [eq]
  exact s _ nilIn _ B.nodes_in _ B.nodes_in

theorem operations : ∀ᶠ M in finiteZFC, ∀ B : Base M, Operations B := by
  filter_upwards [Clean.move,Clean.tags,flatten_mem,PairNames.pairs_mem] with M m t f p B
  exact ⟨⟨m B,t B⟩,f,p⟩

theorem cohen_lift {p : Z → Prop} (h : ∀ᶠ M in finiteZFC, p M) :
    ∀ᶠ M in finiteZFC, ∀ B : Base M, ∀ c, Cohen M c → p (B.ext c) := by
  filter_upwards [operations,survive h] with M o k B c hc
  exact k B (o B) _ (hc.generic B)

theorem cohen_full : ∀ᶠ M in finiteZFC, ∀ B : Base M, ∀ c, Cohen M c →
    FullZFC M → FullZFC (B.ext c) := by
  filter_upwards [operations] with M o B c h
  exact full B (h.generic B) (o B)

theorem cohen_conventional (L : List Instance) : ∃ K : List Instance,
    Sentences.Closed (Sentences.theory K) ∧
    ∀ M : Z, M.IsTransitive → Sentences.Satisfies M (Sentences.theory K) →
    Countable (↥M) → ∃ B : Base M, ∀ c : Cantor, Cohen M c →
      Adjoins M c (B.ext c) ∧ SameStructure M (B.ext c) ∧
      Sentences.Satisfies (B.ext c) (Sentences.theory L) ∧
      Price.Agreement (B.ext c) ∧
      (∀ a : Code, a.raw ∈ M → Price.mass M a = Price.mass (B.ext c) a) ∧
      (FullZFC M → FullZFC (B.ext c)) := by
  apply Sentences.finite_sentences
  filter_upwards [Text.base,same_structure,cohen_lift Text.calc_mem,
    cohen_lift (Sentences.theory_holds L),GroundTrace.agreement,cohen_lift GroundTrace.agreement,
    cohen_full] with M b p k u a d z hm
  let B := b hm
  refine ⟨B,fun c h => ⟨adjoin B h (k B c h),p B c h,u B c h,d B c h,?_,z B c h⟩⟩
  intro x hx
  exact (a _ hx).1.trans (d B c h _ (B.sub h hx)).1.symm

end IU1083.FO
