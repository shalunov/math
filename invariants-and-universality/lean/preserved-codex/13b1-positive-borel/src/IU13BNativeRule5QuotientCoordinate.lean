import IU13BNativeRule5QuotientIso

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Labels
variable {V : ZFCModel.{0}}

/-- Choice is over the actual internal arity. A graph witnessing the
selected coordinate may vary with i and have a proper subdomain of τ. -/
theorem choose_seeds {Ambient A τ α E j P Z c n s : V.obj}
    (qv : QuotientValues V Ambient τ α A E j P Z c) (sm : V.Map s n Z) :
    ∃ z, V.Map z n α ∧ ∀ i, V.mem i n →
      ∃ f F t, V.sub F τ ∧ V.Map f F A ∧ V.atPair j f t ∧ V.atPair t (V.app z i) (V.app s i) := by
  obtain ⟨r,rel⟩ := V.relate n α (push τ (push A (push j (V.env s))))
    (fun q => ∃ f F t x, V.sub F (q 2) ∧ V.Map f F (q 3) ∧ V.atPair (q 4) f t ∧
      V.atPair t (q 1) x ∧ V.atPair (q 5) (q 0) x) (by sets16410)
  change V.Rel n α r (fun i a => ∃ f F t x, V.sub F τ ∧ V.Map f F A ∧ V.atPair j f t ∧
    V.atPair t a x ∧ V.atPair s i x) at rel
  obtain ⟨z,zm,pick⟩ := select rel (by
    intro i hi
    obtain ⟨p,pp,val⟩ := qv.onto _ (sm.2 _ hi).1
    obtain ⟨f,_,a,aa,F,_,ds,fm,_,rfl⟩ := (qv.stock _).mp pp
    obtain ⟨g,b,t,eq,jg,hit⟩ := (qv.graph _ pp _).mp (qv.map.2 _ pp).2
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    rw [val] at hit
    exact ⟨_,aa,_,_,_,_,ds,fm,jg,hit,(sm.2 _ hi).2⟩)
  refine ⟨z,zm,?_⟩
  intro i hi
  obtain ⟨f,F,t,x,ds,fm,jf,hit,ix⟩ := pick _ hi
  rw [map_at sm ix]
  exact ⟨_,_,_,ds,fm,jf,hit⟩

private def ReadAt (V : ZFCModel.{0}) (K i f t x : V.obj) :=
  ∀ z b y, V.atPair K t z → V.atPair z i b → (∀ u, V.atPair z i u → u = b) →
    V.atPair f b y → x = y

private def ReadAtIn (V : ZFCModel.{0}) (X K Q G : V.obj) :=
  ∀ i, V.mem i X → ∀ f, V.mem f X → DeriveOrdered V X Q i f →
  ∀ t, V.mem t X → ∀ z, V.mem z X → ∀ b, V.mem b X → ∀ y, V.mem y X →
    DeriveEdge V X K t z → DeriveEdge V X z i b →
    (∀ u, V.mem u X → DeriveEdge V X z i u → u = b) →
    DeriveEdge V X f b y → DeriveEdge V X G t y

private theorem read_at_adm (V : ZFCModel.{0}) :
    Emb.Adm V (fun X q => ReadAtIn V X (q 0) (q 1) (q 2)) := by
  have pair := derive_ordered_adm V 1 3 4 (by decide) (by decide) (by decide)
  have tz := derive_edge_adm V 0 5 6 (by decide) (by decide) (by decide)
  have ib := derive_edge_adm V 6 3 7 (by decide) (by decide) (by decide)
  have iu := derive_edge_adm V 6 3 9 (by decide) (by decide) (by decide)
  have by' := derive_edge_adm V 4 7 8 (by decide) (by decide) (by decide)
  have ty := derive_edge_adm V 2 5 8 (by decide) (by decide) (by decide)
  have unique := (iu.imp (Emb.equal V 9 7)).all 9
  have read := ((((tz.imp (ib.imp (unique.imp (by'.imp ty)))).all 8).all 7).all 6).all 5
  exact ((pair.imp read).all 4).all 3

/-- Decode a coordinate of a single seed and apply its source name.
No externally finite recursion is used. Values away from an actual
single-valued coordinate may be chosen arbitrarily. -/
theorem resample_coordinate {δ H τ D K S A i f F X Y j : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (kr : V.mem τ (V.app H δ)) (ar : V.mem A (V.app H δ)) (ne : ∃ x, V.mem x A)
    (ds : V.sub D τ) (km : V.Map K D S) (fs : V.sub F τ) (fm : V.Map f F A)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (kx : V.mem K X)
    (ir : V.mem i (V.app H δ)) (fix : V.app j i = i) :
    ∃ G, V.Map G τ A ∧ ∀ t z b y, V.mem t Y → V.atPair (V.app j K) t z → V.atPair z i b →
      (∀ u, V.atPair z i u → u = b) → V.atPair (V.app j f) b y → V.atPair (V.app j G) t y := by
  obtain ⟨r,rel⟩ := V.relate τ A (push K (push i (V.env f)))
    (fun q => ReadAt V (q 2) (q 3) (q 4) (q 0) (q 1)) (by unfold ReadAt; sets16410)
  change V.Rel τ A r (ReadAt V K i f) at rel
  obtain ⟨G,gm,read⟩ := select rel (by
    intro t _
    rcases Classical.em (∃ z b y, V.atPair K t z ∧ V.atPair z i b ∧
        (∀ u, V.atPair z i u → u = b) ∧ V.atPair f b y) with yes|no
    · obtain ⟨z,b,y,tz,_,uniq,by'⟩ := yes
      refine ⟨y,(pair_domain fm by').2,?_⟩
      intro z' b' y' tz' ib' _ b'y'
      have eq := (map_at km tz').symm.trans (map_at km tz)
      subst z'
      rw [uniq _ ib'] at b'y'
      exact (map_at fm by').symm.trans (map_at fm b'y')
    · obtain ⟨a,aa⟩ := ne
      exact ⟨a,aa,fun z b y tz ib u by' => (no ⟨z,b,y,tz,ib,u,by'⟩).elim⟩)
  have fr := rank_map_mem d h (rank_subset_mem h kr fs) ar fm
  have gx := inc _ (rank_map_mem d h kr ar gm)
  have qx := inc _ (rank_limit_closed_ordered h d.1.1 (inaccessible_no_last_rank d) ir fr)
  have src : ReadAtIn V X K (V.ordered i f) G := by
    intro i' ix f' fx ord t tX z zx b bx y yx tz ib uniq by'
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ((derive_ordered_iff tx qx ix fx).mp ord)
    have key := (derive_edge_iff tx kx tX zx).mp tz
    have tk := ds _ (pair_domain km key).1
    have eq := read _ tk z b y key ((derive_edge_iff tx zx ix bx).mp ib)
      (fun u iu => uniq u (derived_edge_mem tx zx iu)
        ((derive_edge_iff tx zx ix (derived_edge_mem tx zx iu)).mpr iu))
      ((derive_edge_iff tx fx bx yx).mp by')
    exact (derive_edge_iff tx gx tX yx).mpr (eq ▸ (gm.2 _ tk).2)
  have target := (e.transfer3 (read_at_adm V) kx qx gx).mp src
  have iy := (e.1.2 _ (inc _ ir)).1
  rw [fix] at iy
  have fy := (e.1.2 _ (inc _ fr)).1
  have pair := e.ordered tx ty qx
  rw [fix] at pair
  have ord := (derive_ordered_iff ty (e.1.2 _ qx).1 iy fy).mpr pair
  refine ⟨G,gm,?_⟩
  intro t z b y tY tz ib uniq by'
  have zy := derived_edge_mem ty (e.1.2 _ kx).1 tz
  have byY := derived_edge_mem ty zy ib
  have yy := derived_edge_mem ty fy by'
  exact (derive_edge_iff ty (e.1.2 _ gx).1 tY yy).mp
    (target _ iy _ fy ord _ tY _ zy _ byY _ yy
      ((derive_edge_iff ty (e.1.2 _ kx).1 tY zy).mpr tz)
      ((derive_edge_iff ty zy iy byY).mpr ib)
      (fun u uy iu => uniq _ ((derive_edge_iff ty zy iy uy).mp iu))
      ((derive_edge_iff ty fy byY yy).mpr by'))

end IU13B1.RankClock.Rule5.Labels
