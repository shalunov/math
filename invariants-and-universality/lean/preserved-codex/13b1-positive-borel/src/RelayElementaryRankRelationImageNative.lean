import RelayElementaryRankRestrictionNative
import RelayFactorClosedProjectNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

/-- Actual nominal pre-collapse elementarity on the bounded original
domain. This constructs the one internal Closed witness algebra (not
an external finite-family surrogate), and therefore handles every
original internal natural arity and its exact least-algebra test. -/
theorem elementary_rank_image_least_relation
    {κ η H J A j n C T D E : V.obj}
    (h : Inaccessible V κ) (v : levels V κ H)
    (h' : Inaccessible V η) (v' : levels V η J)
    (e : Elementary V (V.app H κ) (V.app J η) j)
    (aX : V.mem A (V.app H κ))
    (fix : ∀ n, V.mem n V.omega → V.app j n = n)
    (nn : V.mem n V.omega)
    (src : codes V n A C) (trg : codes V n (V.app j A) T)
    (least : ∀ G, Closed V n A (V.app j A) C T G → V.atPair G D E) :
    V.mem D (V.app H κ) ∧ E = V.app j D := by
  let X := V.app H κ
  let Y := V.app J η
  let U := V.app j A
  have tx := v.trans h.1.1 (at_top _ _)
  have ty := v'.trans h'.1.1 (at_top _ _)
  have aY := (e.1.2 _ aX).1
  have natX := tx _ (rank_omega_mem h v)
  have natY := ty _ (rank_omega_mem h' v')
  have nX := natX _ nn
  have uA : V.sub U (V.app j A) := fun _ h => h
  have uY := ty _ aY
  obtain ⟨P,p⟩ := V.cartesian n A
  have pr := limit_rank_product_object h v nX aX p
  have cX : V.mem C X := rank_subset_mem v (rank_power_mem h v pr)
    (fun z zz => (V.laws.power_spec _ _).mpr
      (fun a aa => (p _).mpr ((LevyGraph.of_map ((src _).mp zz)).1 _ aa)))
  have pX := rank_power_mem h v cX
  have dIn L (lc : V.sub L C) : V.mem L X :=
    tx _ pX _ ((V.laws.power_spec _ _).mpr lc)
  have relBound (R : V.obj) {D i : V.obj} (rel : V.Rel C A R (ReplaceRead V n D i)) :
      V.mem R X := by
    obtain ⟨P,p⟩ := V.cartesian C A
    exact rank_subset_mem v (limit_rank_product_object h v cX aX p)
      (fun z zz => (p _).mpr (rel.1 _ zz))
  have T_eq : T = V.app j C := by
    apply V.laws.ext
    intro x
    constructor
    · intro xt
      have xm := (trg _).mp xt
      have xy := rank_map_mem h' v' (natY _ nn) aY xm
      apply (elementary_full_function_space e tx ty nX aX cX src _ xy).mpr
      rwa [fix _ nn]
    · intro xc
      have xy := ty _ (e.1.2 _ cX).1 _ xc
      have xm := (elementary_full_function_space e tx ty nX aX cX src _ xy).mp xc
      rw [fix _ nn] at xm
      exact (trg _).mpr xm
  have into : V.sub T (V.app j C) := fun a h => T_eq ▸ h
  have TY : V.sub T Y := fun a h => ty _ (e.1.2 _ cX).1 _ (into _ h)
  have rangeAdm : Adm V (fun X z => ∀ x, V.mem x X → ∀ y, V.mem y X →
      graphIn V X (z 0) x y → V.mem y (z 1)) := by
    have g := graphIn_adm_wide V 16 0 3 4 (by decide) (by decide) (by decide)
    refine ((g.imp (Emb.member V 4 1)).all 4 |>.all 3).congr ?_
    intro X s
    simp (disch := decide) only [Function.update_self,Function.update_of_ne]
  obtain ⟨G,Hr⟩ := original_image_relation_family e tx (U := T) pX
  have atoms (i l : V.obj) (ni : V.mem i n) (nl : V.mem l n) (P Q : V.obj) (b : Prop) (pa : atom V C P i l b) (qa : atom V T Q i l b) :
      V.atPair G P Q := by
    have pC : V.sub P C := fun x hx => ((pa _).mp hx).1
    have iw := V.omega_ord.1 _ nn _ ni
    have lw := V.omega_ord.1 _ nn _ nl
    exact (Hr _ _).mpr ⟨pC,image_slice_atom e tx ty aX cX (dIn _ pC)
      (natX _ iw) (natX _ lw) (fix _ iw) (fix _ lw) ni nl src trg into uY b pa qa⟩
  have hc : Closed V n A U C T G := by
    constructor
    · intro i l ni nl P Q isAtom
      exact isAtom.elim (fun e => atoms i l ni nl P Q True e.1 e.2)
        (fun e => atoms i l ni nl P Q False e.1 e.2)
    · intro P Q old L R mC mT
      obtain ⟨pC,sl⟩ := (Hr _ _).mp old
      have lC : V.sub L C := fun x hx => ((mC _).mp hx).1
      exact (Hr _ _).mpr ⟨lC,image_slice_minus e TY into cX (dIn _ pC) (dIn _ lC) sl mC mT⟩
    · intro P Q L R pq lr B W mC mT
      obtain ⟨pC,sl⟩ := (Hr _ _).mp pq
      obtain ⟨lC,sk⟩ := (Hr _ _).mp lr
      have bC : V.sub B C := fun x hx => pC _ ((mC _).mp hx).1
      exact (Hr _ _).mpr ⟨bC,image_slice_meet e TY (dIn _ pC) (dIn _ lC) (dIn _ bC) sl sk mC mT⟩
    · intro i ni P Q old L R mC mT
      obtain ⟨pC,sl⟩ := (Hr _ _).mp old
      have lC : V.sub L C := by
        intro x hx
        obtain ⟨_,_,map,_,_⟩ := (mC _).mp hx
        exact (src _).mpr map
      obtain ⟨B,br⟩ := actual_replace_relation V C A n P i
      have bx := relBound B br
      have iw := V.omega_ord.1 _ nn _ ni
      have wb s a (sm : V.Map s n U) (ay : V.mem a Y) (sa : V.atPair (V.app j B) s a) :
          ∃ l, V.mem l U ∧ V.atPair (V.app j B) s l := by
        have sY := rank_map_mem h' v' (natY _ nn) aY sm
        have old : ∀ x, V.mem x X → ∀ y, V.mem y X →
            graphIn V X B x y → V.mem y A := by
          intro x xx y yy m
          obtain ⟨u,v,_,va,co⟩ := br.1 _ ((graphIn_iff tx bx xx yy).mp m)
          obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) co
          exact va
        have new := (e.transfer3 rangeAdm bx aX aX).mp old
        exact ⟨a,new _ sY _ ay ((graphIn_iff ty (e.1.2 _ bx).1 sY ay).mpr sa),sa⟩
      exact (Hr _ _).mpr ⟨lC,image_slice_project e tx ty aX cX (dIn _ pC) (dIn _ lC)
        bx nX (natX _ iw) (fix _ iw) (fix _ nn) ni src trg into uA pC br wb sl mC mT⟩
  obtain ⟨dc,sl⟩ := (Hr _ _).mp (least G hc)
  have dX := dIn _ dc
  refine ⟨dX,V.laws.ext _ _ (fun x => (sl x).trans ?_)⟩
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have xy := ty _ (e.1.2 _ dX).1 _ h
  have subAdm : Adm V (fun X q => ∀ z, V.mem z X → V.mem z (q 0) → V.mem z (q 1)) := by
    exact (((Emb.member V 2 0).imp (Emb.member V 2 1)).all 2)
  have moved := (e.transfer3 subAdm dX cX cX).mp (fun z _ zd => dc _ zd)
  exact T_eq.symm ▸ moved _ xy h

end IU13B2.Dyadic.InternalTree.Loom
