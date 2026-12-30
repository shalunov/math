import RelayAlignedTupleStockNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Compute the least paired relation for an issuer on a larger transitive
source. The image tuple stock provides the target witnesses for projection
at every internal arity. -/
theorem actual_aligned_least {δ W X Y j A n C T D E : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (M.app W δ) X) (ax : M.mem A (M.app W δ))
    (a0 : ∃ a, M.mem a A) (nw : M.mem n M.omega)
    (cc : codes M n A C) (trg : codes M n (M.app j A) T)
    (least : ∀ G, Closed M n A (M.app j A) C T G → M.atPair G D E) :
    M.mem D (M.app W δ) ∧ E = M.app j D := by
  let U := M.app j A
  have tw := v.trans h.1.1 (at_top _ _)
  have wx := rank_omega_mem h v
  have fix := (actual_selected_omega_fixed el tx ty (inc _ wx)).2
  have aX := inc _ ax
  have natX := tx _ (inc _ wx)
  have nX := natX _ nw
  have uA : M.sub U (M.app j A) := fun _ hz => hz
  have uY := ty _ (el.1.2 _ aX).1
  obtain ⟨P,p⟩ := M.cartesian n A
  have pr := limit_rank_product_object h v (tw _ wx _ nw) ax p
  have low : M.mem C (M.app W δ) := rank_subset_mem v (rank_power_mem h v pr)
    (fun z zz => (M.laws.power_spec _ _).mpr
      (fun a aa => (p _).mpr ((LevyGraph.of_map ((cc _).mp zz)).1 _ aa)))
  have cX := inc _ low
  have pX := inc _ (rank_power_mem h v low)
  have dIn L (lc : M.sub L C) : M.mem L X := inc _ (rank_subset_mem v low lc)
  have relBound (R : M.obj) {D i : M.obj} (rel : M.Rel C A R (ReplaceRead M n D i)) :
      M.mem R X := by
    obtain ⟨Z,z⟩ := M.cartesian C A
    exact inc _ (rank_subset_mem v (limit_rank_product_object h v low ax z)
      (fun a aa => (z _).mpr (rel.1 _ aa)))
  have moved := actual_aligned_tuple_stock h v el tx ty inc ax a0 nw cc
  have eq : T = M.app j C := M.laws.ext _ _ fun x => (trg x).trans (moved x).symm
  have into : M.sub T (M.app j C) := fun _ ht => eq ▸ ht
  have TY : M.sub T Y := fun _ ht => ty _ (el.1.2 _ cX).1 _ (into _ ht)
  have rangeAdm : Adm M (fun X z => ∀ x, M.mem x X → ∀ y, M.mem y X →
      graphIn M X (z 0) x y → M.mem y (z 1)) := by
    have g := graphIn_adm_wide M 16 0 3 4 (by decide) (by decide) (by decide)
    refine ((g.imp (Emb.member M 4 1)).all 4 |>.all 3).congr ?_
    intro X s
    simp (disch := decide) only [Function.update_self,Function.update_of_ne]
  obtain ⟨G,Hr⟩ := original_image_relation_family el tx (U := T) pX
  have atoms (i l : M.obj) (ni : M.mem i n) (nl : M.mem l n) (P Q : M.obj) (b : Prop) (pa : atom M C P i l b) (qa : atom M T Q i l b) :
      M.atPair G P Q := by
    have pC : M.sub P C := fun x hx => ((pa _).mp hx).1
    have iw := M.omega_ord.1 _ nw _ ni
    have lw := M.omega_ord.1 _ nw _ nl
    exact (Hr _ _).mpr ⟨pC,image_slice_atom el tx ty aX cX (dIn _ pC)
      (natX _ iw) (natX _ lw) (fix _ iw) (fix _ lw) ni nl cc trg into uY b pa qa⟩
  have hc : Closed M n A U C T G := by
    constructor
    · intro i l ni nl P Q isAtom
      exact isAtom.elim (fun z => atoms i l ni nl P Q True z.1 z.2)
        (fun z => atoms i l ni nl P Q False z.1 z.2)
    · intro P Q old L R mC mT
      obtain ⟨pC,sl⟩ := (Hr _ _).mp old
      have lC : M.sub L C := fun x hx => ((mC _).mp hx).1
      exact (Hr _ _).mpr ⟨lC,image_slice_minus el TY into cX (dIn _ pC) (dIn _ lC) sl mC mT⟩
    · intro P Q L R pq lr B W mC mT
      obtain ⟨pC,sl⟩ := (Hr _ _).mp pq
      obtain ⟨lC,sk⟩ := (Hr _ _).mp lr
      have bC : M.sub B C := fun x hx => pC _ ((mC _).mp hx).1
      exact (Hr _ _).mpr ⟨bC,image_slice_meet el TY (dIn _ pC) (dIn _ lC) (dIn _ bC) sl sk mC mT⟩
    · intro i ni P Q old L R mC mT
      obtain ⟨pC,sl⟩ := (Hr _ _).mp old
      have lC : M.sub L C := by
        intro x hx
        obtain ⟨_,_,map,_,_⟩ := (mC _).mp hx
        exact (cc _).mpr map
      obtain ⟨B,br⟩ := actual_replace_relation M C A n P i
      have bx := relBound B br
      have iw := M.omega_ord.1 _ nw _ ni
      have wb s a (sm : M.Map s n U) (ay : M.mem a Y) (sa : M.atPair (M.app j B) s a) :
          ∃ l, M.mem l U ∧ M.atPair (M.app j B) s l := by
        have sY := TY _ ((trg _).mpr sm)
        have old : ∀ x, M.mem x X → ∀ y, M.mem y X →
            graphIn M X B x y → M.mem y A := by
          intro x xx y yy m
          obtain ⟨u,v,_,va,co⟩ := br.1 _ ((graphIn_iff tx bx xx yy).mp m)
          obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) co
          exact va
        have new := (el.transfer3 rangeAdm bx aX aX).mp old
        exact ⟨a,new _ sY _ ay ((graphIn_iff ty (el.1.2 _ bx).1 sY ay).mpr sa),sa⟩
      exact (Hr _ _).mpr ⟨lC,image_slice_project el tx ty aX cX (dIn _ pC) (dIn _ lC)
        bx nX (natX _ iw) (fix _ iw) (fix _ nw) ni cc trg into uA pC br wb sl mC mT⟩
  obtain ⟨dc,sl⟩ := (Hr _ _).mp (least G hc)
  have sub := elementary_sub el ty (dIn _ dc) cX dc
  refine ⟨rank_subset_mem v low dc,M.laws.ext _ _ (fun x => (sl x).trans ?_)⟩
  exact ⟨And.right,fun hd => ⟨eq.symm ▸ sub _ hd,hd⟩⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
