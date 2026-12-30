import IU13BNativeRule5QuotientMostowski
import IU13BNativeRule5QuotientDifference
import IU13BNativeRule5FixedRange

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

theorem QuotientValues.occurs {Ambient X Y j τ α A E P Z c x : V.obj}
    (qv : QuotientValues V Ambient τ α A E j P Z c)
    (e : Elementary V X Y j) (xz : V.mem x Z) :
    ∃ f a F, V.mem f X ∧ V.mem a α ∧ V.Map f F A ∧ V.atPair (V.app j f) a x := by
  obtain ⟨p,pp,rfl⟩ := qv.onto _ xz
  obtain ⟨f,_,a,aa,F,_,_,fm,_,rfl⟩ := (qv.stock _).mp pp
  obtain ⟨g,b,t,eq,jg,hit⟩ := (qv.graph _ pp _).mp (qv.map.2 _ pp).2
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  rw [← map_at e.1 jg] at hit
  exact ⟨_,_,_,(pair_domain e.1 jg).1,aa,fm,hit⟩

/-- Pull two arbitrary representatives back to one seed coding the
ordered pair of their original arguments. A single source choice then
separates any two distinct target values by a third represented value. -/
theorem QuotientValues.extensional {δ H Ambient X Y j τ α E P Z c : V.obj}
    (qv : QuotientValues V Ambient τ α (V.app H (V.succ α)) E j P Z c)
    (d : Inaccessible V δ) (h : levels V δ H) (incl : V.sub (V.app H δ) Ambient)
    (k : Inaccessible V τ) (ta : V.mem τ α) (ad : V.mem α δ) (ha : Inaccessible V α)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (load : V.sub (V.app H α) Y) (jump : V.mem α (V.app j τ))
    (seed : ∀ D a, V.sub D τ → V.mem a α →
      (Scope.SeedMember V Ambient V.empty V.one E D a ↔ V.mem a (V.app j D))) :
    ∀ x y, V.mem x Z → V.mem y Z → x ≠ y → ∃ z, V.mem z Z ∧ Labels.Diff V z x y := by
  have td := d.1.1.1 _ ad _ ta
  have kr := h.ordinals d.1.1 (at_top _ _) _ td
  have ar := (quotient_successor d h ad Ambient).1
  have sr : V.mem (V.app H τ) (V.app H δ) :=
    (h.2 _ (at_top _ _) _).mpr ⟨_,td,fun _ z => z⟩
  have tr := h.trans d.1.1 (below_top (inaccessible_succ_mem d ad))
  have ne : ∃ z, V.mem z (V.app H (V.succ α)) :=
    ⟨_,h.ordinals d.1.1 (below_top (inaccessible_succ_mem d ad)) _ (at_top _ _)⟩
  obtain ⟨D,K,ds,km,decoder⟩ := unary_level_decoder d h k td ad ha e tx ty inc load jump
  have kx := inc _ (rank_map_mem d h (rank_subset_mem h kr ds) sr km)
  have aki := e.map_trans ty (inc _ kr) k.1.1.1 _ jump
  have below (a) (aa : V.mem a α) := ty _ (e.1.2 _ (inc _ kr)).1 _ (aki _ aa)
  obtain ⟨U,u⟩ := h.restrict d.1.1 ad
  have ord := u.ordinals ha.1.1 (at_top _ _)
  intro x y xz yz neq
  obtain ⟨f,a,F,fx,aa,fm,ax⟩ := qv.occurs e xz
  obtain ⟨g,b,G,gx,ba,gm,by'⟩ := qv.occurs e yz
  have pair : V.mem (V.ordered a b) (V.app H α) := by
    rw [h.agree u d.1.1 (below_top ad) (at_top _ _)]
    exact rank_limit_closed_ordered u ha.1.1 (inaccessible_no_last_rank ha) (ord _ aa) (ord _ ba)
  obtain ⟨i,ia,_,key⟩ := decoder _ pair
  obtain ⟨l,lm,left⟩ := Labels.pull_coordinate true d h kr ar ne ds km fm e tx ty inc kx fx
  obtain ⟨r,rm,right⟩ := Labels.pull_coordinate false d h kr ar ne ds km gm e tx ty inc kx gx
  have lx := left i a b x (below _ ia) (below _ aa) (below _ ba) key ax
  have ry := right i a b y (below _ ia) (below _ aa) (below _ ba) key by'
  obtain ⟨w,wm,sep⟩ := Labels.separate_coordinate d h kr ar tr lm rm e tx ty inc
  obtain ⟨z,wz,diff⟩ := sep i x y (below _ ia) lx ry neq
  have wr := rank_map_mem d h kr ar wm
  have id : V.sub τ τ := fun _ x => x
  have pp := (qv.stock (V.ordered w i)).mpr
    ⟨_,incl _ wr,_,ia,_,incl _ kr,id,wm,(seed _ _ id ia).mpr (aki _ ia),rfl⟩
  have pz := (qv.graph _ pp _).mpr ⟨_,_,_,rfl,(e.1.2 _ (inc _ wr)).2,wz⟩
  exact ⟨_,(pair_domain qv.map pz).2,diff⟩

/-- Mostowski collapse of the literal internal membership relation.
Only internal separation and foundation are used for well-foundedness. -/
theorem range_iso_of_extensional {Z : V.obj}
    (ext : ∀ x y, V.mem x Z → V.mem y Z → x ≠ y → ∃ z, V.mem z Z ∧ Labels.Diff V z x y) :
    ∃ T G, RangeIso V Z T G := by
  obtain ⟨μ,m⟩ := V.relate Z Z (V.env Z) (fun q => V.mem (q 0) (q 1)) (by sets16410)
  change V.Rel Z Z μ V.mem at m
  have wf : Mostowski.InternallyWellFounded V Z μ := by
    rintro B bs ⟨w,wb⟩
    obtain ⟨x,xb,least⟩ := V.laws.foundation B (nonempty_set wb)
    exact ⟨x,xb,fun y yb yx => least y ((m.2 _ _ (bs _ yb) (bs _ xb)).mp yx) yb⟩
  obtain ⟨T,G,gm,go,gi,tr,mem⟩ := Mostowski.actual_internal_mostowski wf (by
    intro x y xz yz ne
    obtain ⟨z,zz,diff⟩ := ext x y xz yz ne
    refine ⟨z,zz,?_⟩
    rw [m.2 _ _ zz xz,m.2 _ _ zz yz]
    exact diff)
  exact ⟨_,_,gm,go,gi,tr,fun x y xz yz => (mem _ _ xz yz).trans (m.2 _ _ xz yz)⟩

theorem QuotientValues.range_iso {δ H Ambient X Y j τ α E P Z c : V.obj}
    (qv : QuotientValues V Ambient τ α (V.app H (V.succ α)) E j P Z c)
    (d : Inaccessible V δ) (h : levels V δ H) (incl : V.sub (V.app H δ) Ambient)
    (k : Inaccessible V τ) (ta : V.mem τ α) (ad : V.mem α δ) (ha : Inaccessible V α)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (load : V.sub (V.app H α) Y) (jump : V.mem α (V.app j τ))
    (seed : ∀ D a, V.sub D τ → V.mem a α →
      (Scope.SeedMember V Ambient V.empty V.one E D a ↔ V.mem a (V.app j D))) :
    V.sub (V.app H α) Z ∧ ∃ T G, RangeIso V Z T G ∧ V.sub (V.app H α) T ∧
      ∀ x, V.mem x (V.app H α) → V.app G x = x := by
  have cover := qv.full_cover d h incl k ta ad ha e tx ty inc load jump seed
  obtain ⟨T,G,iso⟩ := range_iso_of_extensional
    (qv.extensional d h incl k ta ad ha e tx ty inc load jump seed)
  have fixed := iso.fixed (h.trans d.1.1 (below_top ad)) cover
  exact ⟨cover,T,G,iso,fun x hx => fixed _ hx ▸ (iso.map.2 _ (cover _ hx)).1,fixed⟩

end IU13B1.RankClock.Rule5
