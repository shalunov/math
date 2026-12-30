import RelayAlignedOldTupleNative
import RelayAlignedOldReplaceNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

/-- Restrict the first coordinate of the image relation to a supplied
stock. The stock may be strictly smaller than the ambient power set. -/
private theorem aligned_old_relation_family {X Y p R T : M.obj}
    (el : Elementary M X Y p) (inside : M.sub R X) :
    ∃ G, ∀ P Q, M.atPair G P Q ↔ M.mem P R ∧ ImageSlice M p T P Q := by
  obtain ⟨G,r⟩ := M.relate R (M.power T) (push p (M.env T))
    (fun s => ∃ A, M.atPair (s 2) (s 0) A ∧
      ∀ t, M.mem t (s 1) ↔ M.mem t (s 3) ∧ M.mem t A) (by sets16410)
  change M.Rel R (M.power T) G (fun P Q => ∃ A, M.atPair p P A ∧
    ∀ t, M.mem t Q ↔ M.mem t T ∧ M.mem t A) at r
  refine ⟨G,?_⟩
  intro P Q
  constructor
  · intro pq
    obtain ⟨a,b,ar,bt,eq⟩ := r.1 _ pq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    obtain ⟨z,pz,read⟩ := (r.2 _ _ ar bt).mp pq
    rw [← map_at el.1 pz] at read
    exact ⟨ar,read⟩
  · rintro ⟨pr,sl⟩
    have qt := (M.laws.power_spec _ _).mpr (fun t ht => ((sl t).mp ht).1)
    exact (r.2 _ _ pr qt).mpr ⟨_,(el.1.2 _ (inside _ pr)).2,sl⟩

/-- The lifted product of the two old power sets is closed in the new
model. Applying each operation on a diagonal pair keeps the first
coordinate old throughout the simultaneous image calculation. -/
theorem actual_aligned_old_least {δ W A n C : V.obj} {X Y p T D E : M.obj}
    (e : Inclusion V M) (h : Inaccessible V δ) (v : levels V δ W)
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (e.j (V.app W δ)) X) (ax : V.mem A (V.app W δ))
    (a0 : ∃ a, V.mem a A) (nw : V.mem n V.omega)
    (cc : codes V n A C) (trg : codes M (e.j n) (M.app p (e.j A)) T)
    (least : ∀ G, Closed M (e.j n) (e.j A) (M.app p (e.j A)) (e.j C) T G →
      M.atPair G D E) :
    M.mem D (e.j (V.power C)) ∧ E = M.app p D := by
  let U := M.app p (e.j A)
  have tw := v.trans h.1.1 (at_top _ _)
  have wx := rank_omega_mem h v
  have wn : M.mem M.omega X := e.natural ▸ inc _ ((e.mem _ _).mpr wx)
  have nn : M.mem (e.j n) M.omega := e.natural ▸ (e.mem _ _).mpr nw
  have fix := (actual_selected_omega_fixed el tx ty wn).2
  have aX := inc _ ((e.mem _ _).mpr ax)
  have natX := tx _ wn
  have nX := natX _ nn
  have uA : M.sub U (M.app p (e.j A)) := fun _ hz => hz
  have uY := ty _ (el.1.2 _ aX).1
  obtain ⟨R,r⟩ := V.cartesian n A
  have pr := limit_rank_product_object h v (tw _ wx _ nw) ax r
  have low : V.mem C (V.app W δ) := rank_subset_mem v (rank_power_mem h v pr)
    (fun z zz => (V.laws.power_spec _ _).mpr
      (fun a aa => (r _).mpr ((LevyGraph.of_map ((cc _).mp zz)).1 _ aa)))
  have cX := inc _ ((e.mem _ _).mpr low)
  have pX := inc _ ((e.mem _ _).mpr (rank_power_mem h v low))
  have dIn : M.sub (e.j (V.power C)) X := tx _ pX
  have asSub P (hp : M.mem P (e.j (V.power C))) : M.sub P (e.j C) := by
    obtain ⟨B,bp,rfl⟩ := (e.members _ _).mp hp
    intro z zb
    obtain ⟨a,ab,rfl⟩ := (e.members _ _).mp zb
    exact (e.mem _ _).mpr (((V.laws.power_spec _ _).mp bp) _ ab)
  have src := actual_inclusion_codes e nw cc
  obtain ⟨Z,prod⟩ := V.cartesian (V.power C) (V.power C)
  have cl := actual_inclusion_closed e cc cc src src (full_product_is_closed cc cc prod)
  have product := lift_product e prod
  have diag P : M.atPair (e.j Z) P P ↔ M.mem P (e.j (V.power C)) := by
    constructor
    · intro pp
      obtain ⟨a,b,ap,_,eq⟩ := (product _).mp pp
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
      exact ap
    · exact fun hp => (product _).mpr ⟨_,_,hp,hp,rfl⟩
  have moved := actual_aligned_old_tuple e h v el tx ty inc ax a0 nw cc
  have eq : T = M.app p (e.j C) := M.laws.ext _ _ fun x => (trg x).trans (moved x).symm
  have into : M.sub T (M.app p (e.j C)) := fun _ ht => eq ▸ ht
  have TY : M.sub T Y := fun _ ht => ty _ (el.1.2 _ cX).1 _ (into _ ht)
  have rangeAdm : Adm M (fun X z => ∀ x, M.mem x X → ∀ y, M.mem y X →
      graphIn M X (z 0) x y → M.mem y (z 1)) := by
    have g := graphIn_adm_wide M 16 0 3 4 (by decide) (by decide) (by decide)
    refine ((g.imp (Emb.member M 4 1)).all 4 |>.all 3).congr ?_
    intro X s
    simp (disch := decide) only [Function.update_self,Function.update_of_ne]
  obtain ⟨G,Hr⟩ := aligned_old_relation_family (T := T) el dIn
  have hc : Closed M (e.j n) (e.j A) U (e.j C) T G := by
    constructor
    · intro i l ni nl P Q isAtom
      have hp : M.mem P (e.j (V.power C)) := by
        apply (diag _).mp
        apply cl.atoms _ _ ni nl
        exact isAtom.elim (fun z => .inl ⟨z.1,z.1⟩) (fun z => .inr ⟨z.1,z.1⟩)
      have iw := M.omega_ord.1 _ nn _ ni
      have lw := M.omega_ord.1 _ nn _ nl
      refine (Hr _ _).mpr ⟨hp,?_⟩
      rcases isAtom with ⟨pa,qa⟩|⟨pa,qa⟩
      · exact image_slice_atom el tx ty aX cX (dIn _ hp) (natX _ iw) (natX _ lw)
          (fix _ iw) (fix _ lw) ni nl src trg into uY True pa qa
      · exact image_slice_atom el tx ty aX cX (dIn _ hp) (natX _ iw) (natX _ lw)
          (fix _ iw) (fix _ lw) ni nl src trg into uY False pa qa
    · intro P Q old L R mC mT
      obtain ⟨hp,sl⟩ := (Hr _ _).mp old
      have hl := (diag _).mp (cl.neg _ _ ((diag _).mpr hp) _ _ mC mC)
      exact (Hr _ _).mpr ⟨hl,image_slice_minus el TY into cX (dIn _ hp) (dIn _ hl) sl mC mT⟩
    · intro P Q L R pq lr B Z' mC mT
      obtain ⟨hp,sl⟩ := (Hr _ _).mp pq
      obtain ⟨hl,sk⟩ := (Hr _ _).mp lr
      have hb := (diag _).mp (cl.conj _ _ _ _ ((diag _).mpr hp) ((diag _).mpr hl) _ _ mC mC)
      exact (Hr _ _).mpr ⟨hb,image_slice_meet el TY (dIn _ hp) (dIn _ hl) (dIn _ hb) sl sk mC mT⟩
    · intro i ni P Q old L R mC mT
      obtain ⟨hp,sl⟩ := (Hr _ _).mp old
      have hl := (diag _).mp (cl.some _ ni _ _ ((diag _).mpr hp) _ _ mC mC)
      obtain ⟨B,bl,br⟩ := actual_aligned_old_replace e h v ax nw cc hp ni
      have bx := inc _ bl
      have iw := M.omega_ord.1 _ nn _ ni
      have wb s a (sm : M.Map s (e.j n) U) (ay : M.mem a Y) (sa : M.atPair (M.app p B) s a) :
          ∃ l, M.mem l U ∧ M.atPair (M.app p B) s l := by
        have sY := TY _ ((trg _).mpr sm)
        have old : ∀ x, M.mem x X → ∀ y, M.mem y X →
            graphIn M X B x y → M.mem y (e.j A) := by
          intro x xx y yy m
          obtain ⟨u,w,_,wa,co⟩ := br.1 _ ((graphIn_iff tx bx xx yy).mp m)
          obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) co
          exact wa
        have new := (el.transfer3 rangeAdm bx aX aX).mp old
        exact ⟨a,new _ sY _ ay ((graphIn_iff ty (el.1.2 _ bx).1 sY ay).mpr sa),sa⟩
      exact (Hr _ _).mpr ⟨hl,image_slice_project el tx ty aX cX (dIn _ hp) (dIn _ hl)
        bx nX (natX _ iw) (fix _ iw) (fix _ nn) ni src trg into uA (asSub _ hp) br wb sl mC mT⟩
  obtain ⟨hd,sl⟩ := (Hr _ _).mp (least G hc)
  have sub := elementary_sub el ty (dIn _ hd) cX (asSub _ hd)
  refine ⟨hd,M.laws.ext _ _ (fun x => (sl x).trans ?_)⟩
  exact ⟨And.right,fun xd => ⟨eq.symm ▸ sub _ xd,xd⟩⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
