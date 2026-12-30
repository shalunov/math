import IU13BNativeRule5CollapsedValues
import IU13BNativeRule5QuotientCover

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 34000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- Intersect each actual value with K before changing its seed.
The partial domain D is preserved exactly. -/
private theorem omit_restrict {D A f : V.obj} (fm : V.Map f D A) (K : V.obj) :
    ∃ g, V.Map g D (V.power K) ∧ ∀ b y z x, V.atPair f b y → V.atPair g b z →
      V.mem x K → (V.mem x y ↔ V.mem x z) := by
  obtain ⟨g,r⟩ := V.relate D (V.power K) (push f (V.env K))
    (fun s => ∃ y, V.atPair (s 2) (s 0) y ∧
      ∀ x, V.mem x (s 1) ↔ V.mem x (s 3) ∧ V.mem x y) (by sets16410)
  change V.Rel D (V.power K) g (fun b z => ∃ y, V.atPair f b y ∧
    ∀ x, V.mem x z ↔ V.mem x K ∧ V.mem x y) at r
  obtain ⟨gm,_⟩ := r.map (by
    intro b bd
    obtain ⟨z,cut⟩ := V.cut K (V.env (V.app f b))
      (fun s => V.mem (s 0) (s 1)) (by sets16410)
    change ∀ x, V.mem x z ↔ V.mem x K ∧ V.mem x (V.app f b) at cut
    refine ⟨z,(V.laws.power_spec _ _).mpr (fun x hx => ((cut x).mp hx).1),
      ⟨_,(fm.2 _ bd).2,cut⟩,?_⟩
    rintro z' _ ⟨y,by',read⟩
    rw [←map_at fm by'] at read
    exact V.laws.ext _ _ fun x => (read x).trans (cut x).symm)
  refine ⟨g,gm,?_⟩
  intro b y z x by' bz xk
  obtain ⟨bd,zp⟩ := pair_domain gm bz
  obtain ⟨y',hit,read⟩ := (r.2 _ _ bd zp).mp bz
  rw [←map_at fm hit,map_at fm by'] at read
  exact ⟨fun xy => (read _).mpr ⟨xk,xy⟩,fun xz => ((read _).mp xz).2⟩

/-- Transfer only the bounded intersection equation. This needs neither
a powerset in the target nor a presupposed collapse of that powerset. -/
private theorem omit_transfer {X Y j f g K : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (fx : V.mem f X) (gx : V.mem g X) (kx : V.mem K X)
    (share : ∀ b y z x, V.atPair f b y → V.atPair g b z →
      V.mem x K → (V.mem x y ↔ V.mem x z)) :
    ∀ a y z x, V.mem a Y → V.atPair (V.app j f) a y → V.atPair (V.app j g) a z →
      V.mem x (V.app j K) → (V.mem x y ↔ V.mem x z) := by
  have adm : Emb.Adm V (fun M q =>
      ∀ b, V.mem b M → ∀ y, V.mem y M → ∀ z, V.mem z M → ∀ x, V.mem x M →
        DeriveEdge V M (q 0) b y → DeriveEdge V M (q 1) b z →
        V.mem x (q 2) → (V.mem x y ↔ V.mem x z)) := by
    have fy := derive_edge_adm V 0 3 4 (by decide) (by decide) (by decide)
    have gz := derive_edge_adm V 1 3 5 (by decide) (by decide) (by decide)
    have test := (Emb.member V 6 2).imp ((Emb.member V 6 4).iff (Emb.member V 6 5))
    exact ((((fy.imp (gz.imp test)).all 6).all 5).all 4).all 3
  have target := (e.transfer3 adm fx gx kx).mp (by
    intro b bx y yx z zx x _ fy gz xk
    exact share b y z x ((derive_edge_iff tx fx bx yx).mp fy)
      ((derive_edge_iff tx gx bx zx).mp gz) xk)
  intro a y z x ay fy gz xk
  have jf := (e.1.2 _ fx).1
  have jg := (e.1.2 _ gx).1
  have yy := Unary.edge_mem ty jf fy
  have zy := Unary.edge_mem ty jg gz
  exact target a ay y yy z zy x (ty _ (e.1.2 _ kx).1 _ xk)
    ((derive_edge_iff ty jf ay yy).mpr fy) ((derive_edge_iff ty jg ay zy).mpr gz) xk

/-- For each value in the uncollapsed range, produce a small
representative agreeing on its own membership. The unary decoder
puts this representative inside the image of the clipping level. -/
private theorem omit_representative {δ H Ambient X Y j τ α E P Z c : V.obj}
    (qv : QuotientValues V Ambient τ α (V.app H (V.succ α)) E j P Z c)
    (d : Inaccessible V δ) (h : levels V δ H) (incl : V.sub (V.app H δ) Ambient)
    (k : Inaccessible V τ) (ta : V.mem τ α) (ad : V.mem α δ) (ha : Inaccessible V α)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (load : V.sub (V.app H α) Y) (jump : V.mem α (V.app j τ))
    (seed : ∀ D a, V.sub D τ → V.mem a α →
      (Scope.SeedMember V Ambient V.empty V.one E D a ↔ V.mem a (V.app j D)))
    {y : V.obj} (yz : V.mem y Z) :
    ∃ p, V.mem p (V.app H α) ∧ V.mem p P ∧ (V.mem p y ↔ V.mem p (V.app c p)) := by
  obtain ⟨r,rp,ry⟩ := qv.onto _ yz
  obtain ⟨f,_,a,aa,D,_,ds,fm,sa,rfl⟩ := (qv.stock _).mp rp
  have td := d.1.1.1 _ ad _ ta
  have saδ := inaccessible_succ_mem d ad
  have τδ := h.ordinals d.1.1 (at_top _ _) _ td
  have dr := rank_subset_mem h τδ ds
  have ar := (quotient_successor d h ad Ambient).1
  have fr := rank_map_mem d h dr ar fm
  have kr : V.mem (V.app H τ) (V.app H δ) :=
    (h.2 _ (at_top _ _) _).mpr ⟨_,td,fun _ x => x⟩
  obtain ⟨g,gm,share⟩ := omit_restrict fm (V.app H τ)
  have ga : V.Map g D (V.app H (V.succ α)) := by
    refine ⟨gm.1,fun b bd => ⟨?_,(gm.2 _ bd).2⟩⟩
    exact (h.2 _ (below_top saδ) _).mpr
      ⟨τ,below_top ta,(V.laws.power_spec _ _).mp (gm.2 _ bd).1⟩
  have gr := rank_map_mem d h dr ar ga
  let p := V.ordered g a
  have pa : V.mem p (V.app H α) := by
    obtain ⟨W,w⟩ := h.restrict d.1.1 ad
    have same := h.agree w d.1.1 (below_top ad) (at_top _ _)
    have τa := w.ordinals ha.1.1 (at_top _ _) _ ta
    have ka : V.mem (V.app H τ) (V.app W α) := by
      rw [h.agree w d.1.1 (below_top ad) (below_top ta)]
      exact (w.2 _ (at_top _ _) _).mpr ⟨τ,ta,fun _ x => x⟩
    have small := rank_map_mem ha w (rank_subset_mem w τa ds) (rank_power_mem ha w ka) gm
    rw [same]
    exact rank_limit_closed_ordered w ha.1.1 (inaccessible_no_last_rank ha)
      small (w.ordinals ha.1.1 (at_top _ _) _ aa)
  have pp : V.mem p P := (qv.stock p).mpr
    ⟨g,incl _ gr,a,aa,D,incl _ dr,ds,ga,sa,rfl⟩
  have ak := (seed D a ds aa).mp sa
  have fx := inc _ fr
  have gx := inc _ gr
  have jfm := quotient_map_image e tx ty fx (inc _ dr) (inc _ ar) fm
  have jgm := quotient_map_image e tx ty gx (inc _ dr) (inc _ ar) ga
  have ay := ty _ (e.1.2 _ (inc _ dr)).1 _ ak
  have pk : V.mem p (V.app j (V.app H τ)) := by
    obtain ⟨B,u,bs,um,read⟩ := unary_level_decoder d h k td ad ha e tx ty inc load jump
    have br := rank_subset_mem h τδ bs
    have ur := rank_map_mem d h br kr um
    have ju := quotient_map_image e tx ty (inc _ ur) (inc _ br) (inc _ kr) um
    obtain ⟨_,_,_,hit⟩ := read _ pa
    exact (pair_domain ju hit).2
  have fy : V.atPair (V.app j f) a y := by
    rw [←ry,qv.value _ _ rp]
    exact (jfm.2 _ ak).2
  have gz : V.atPair (V.app j g) a (V.app c p) := by
    rw [qv.value g a pp]
    exact (jgm.2 _ ak).2
  exact ⟨p,pa,pp,omit_transfer e tx ty fx gx (inc _ kr) share _ _ _ _ ay fy gz pk⟩

/-- The actual transitive collapse omits a subset of Vα. The
diagonal set is separated inside V using the two supplied graphs.
It never requires the range or the collapse map to be in Vα. -/
theorem QuotientValues.omit {δ H Ambient X Y j τ α E P Z c : V.obj}
    (qv : QuotientValues V Ambient τ α (V.app H (V.succ α)) E j P Z c)
    (d : Inaccessible V δ) (h : levels V δ H) (incl : V.sub (V.app H δ) Ambient)
    (k : Inaccessible V τ) (ta : V.mem τ α) (ad : V.mem α δ) (ha : Inaccessible V α)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (load : V.sub (V.app H α) Y) (jump : V.mem α (V.app j τ))
    (seed : ∀ D a, V.sub D τ → V.mem a α →
      (Scope.SeedMember V Ambient V.empty V.one E D a ↔ V.mem a (V.app j D)))
    {T G : V.obj} (iso : RangeIso V Z T G) (incZ : V.sub (V.app H α) Z) :
    ∃ w, V.mem w (V.app H (V.succ α)) ∧ ¬ V.mem w T := by
  obtain ⟨w,cut⟩ := V.cut (V.app H α) (push c (V.env G))
    (fun s => ¬ ∃ y z, V.atPair (s 1) (s 0) y ∧ V.atPair (s 2) y z ∧ V.mem (s 0) z)
    (by sets16410)
  change ∀ p, V.mem p w ↔ V.mem p (V.app H α) ∧
    ¬ ∃ y z, V.atPair c p y ∧ V.atPair G y z ∧ V.mem p z at cut
  have wa : V.mem w (V.app H (V.succ α)) :=
    (h.2 _ (below_top (inaccessible_succ_mem d ad)) _).mpr
      ⟨α,at_top _ _,fun p pw => ((cut _).mp pw).1⟩
  refine ⟨w,wa,?_⟩
  intro wt
  obtain ⟨y,yz,gy⟩ := iso.onto _ wt
  obtain ⟨p,pa,pp,share⟩ := omit_representative qv d h incl k ta ad ha e tx ty inc load jump seed yz
  have pz := incZ _ pa
  have cz := (qv.map.2 _ pp).1
  have fixed := iso.fixed (h.trans d.1.1 (below_top ad)) incZ p pa
  have left := iso.mem _ _ pz yz
  have right := iso.mem _ _ pz cz
  rw [fixed,gy] at left
  rw [fixed] at right
  have equiv := (left.trans share).trans right.symm
  have notin : ¬ V.mem p w := fun pw =>
    ((cut p).mp pw).2 ⟨_,_,(qv.map.2 _ pp).2,(iso.map.2 _ cz).2,equiv.mp pw⟩
  apply notin
  apply (cut p).mpr
  refine ⟨pa,?_⟩
  rintro ⟨b,z,pb,bz,pz'⟩
  rw [←map_at iso.map bz,←map_at qv.map pb] at pz'
  exact notin (equiv.mpr pz')

end IU13B1.RankClock.Rule5
