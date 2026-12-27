import IU11122EssentialJoin

/-! Ground Boolean bank for checked membership queries to one name below
one condition. The coordinate factor and all the events precede the
generic. No assumption on the interpretation of the name is needed. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2600
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
variable {V : ZFCModel.{0}} {j k x b μ D C E p q τ a d n f e t Q : V.obj}

def Value (V : ZFCModel.{0}) (C E b μ z p τ q e : V.obj) : Prop :=
  ∃ D, Family V C E p τ q D ∧ Representative V b μ z p D e

theorem dValue (V : ZFCModel.{0}) (C E b μ z p τ q e : Nat) :
    V.D (fun s => Value V (s C) (s E) (s b) (s μ) (s z) (s p) (s τ) (s q) (s e)) := by
  unfold Value
  apply D.some
  exact (dFamily V (C+1) (E+1) (p+1) (τ+1) (q+1) 0).both
    (dRepresentative V (b+1) (μ+1) (z+1) (p+1) 0 (e+1))

theorem assemble (alg : Algebra V j x b) (pr : Probability V.toSets x b μ)
    (A : Presentation (randomOrder V.laws pr)) (hp : Positive V.toSets b μ p)
    (τ : V.obj) (hq : V.Map q V.omega Q) :
    ∃ f, V.Map f V.omega b ∧ ∀ n, V.mem n V.omega →
      Value V A.carrier A.edges b μ V.empty p τ (V.app q n) (V.app f n) := by
  obtain ⟨R,hR⟩ := V.relate V.omega b (push A.carrier (push A.edges (push b (push μ
      (push V.empty (push p (push τ (V.env q))))))))
    (fun s => ∃ v, V.atPair (s 9) (s 0) v ∧
      Value V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) v (s 1))
    (by
      apply D.some
      exact (D.atPair V 13 1 0).both (dValue V 6 7 8 9 10 11 12 0 2))
  have total (n) (hn : V.mem n V.omega) : ∃ a, V.mem a b ∧ ∃ v, V.atPair q n v ∧
      Value V A.carrier A.edges b μ V.empty p τ v a := by
    obtain ⟨D,hD⟩ := family_exists V A.carrier A.edges p τ (V.app q n)
    obtain ⟨a,ha⟩ := exists_representative alg pr hp.1 (family_down A hD)
      (fun _ h => family_below A hD h)
    exact ⟨a,ha.1,_,(hq.2 n hn).2,D,hD,ha⟩
  obtain ⟨f,mf,sel⟩ := select hR total
  refine ⟨f,mf,?_⟩
  intro n hn
  obtain ⟨v,ev,hv⟩ := sel n hn
  have eq : V.app q n = v := map_at hq ev
  rw [eq]
  exact hv

/-- Readback for an arbitrary internal sequence, without assuming the
sequence itself is increasing. Ground-coded decision is essential. -/
theorem union_truth (alg : Algebra V j x b) (pr : Probability V.toSets x b μ)
    (mf : V.Map f V.omega b) (un : UnionSeq V.toSets f e)
    {G : Set V.obj} (g : Generic (randomOrder V.laws pr) G) :
    e ∈ G ↔ ∃ n, V.mem n V.omega ∧ V.app f n ∈ G := by
  have me := pr.1.2.2.2 _ _ mf un
  have sub (n) (hn : V.mem n V.omega) : V.sub (V.app f n) e :=
    fun i h => (un i).mpr ⟨n,hn,h⟩
  constructor
  · intro he
    obtain ⟨D,hD⟩ := downward_code V.laws mf
    obtain ⟨r,hr,yes|no⟩ := g.ground D
    · obtain ⟨_,n,hn,s⟩ := (hD _).mp yes
      exact ⟨n,hn,lift_event V.laws pr g hr (mf.2 _ hn).1 (agrees_sub V.laws pr s)⟩
    obtain ⟨P,hP⟩ := V.cut D (push μ (V.env V.empty))
      (fun z => ¬ V.atPair (z 1) (z 0) (z 2)) (by int16410)
    obtain ⟨C,pool⟩ := pool_exists V b μ e P
    have fc : V.Map f V.omega C := by
      refine ⟨mf.1,?_⟩
      intro n hn
      refine ⟨(pool _).mpr ⟨(mf.2 n hn).1,sub n hn,?_⟩,(mf.2 n hn).2⟩
      intro u mu su nz
      exact ⟨u,(hP _).mpr ⟨(hD _).mpr ⟨mu,n,hn,su⟩,nz⟩,fun _ h => h⟩
    obtain ⟨w,mw,inc,pref⟩ := prefix_maps fc (pool_cup alg pr pool)
    have cb : V.sub C b := fun i h => ((pool _).mp h).1
    have rich := rich_limit pr (map_widen mw cb) inc (prefix_un fc un pref)
      (fun n hn => ((pool _).mp (mw.2 n hn).1).2.2)
    have vr : Positive V.toSets b μ r := g.valid _ hr
    obtain ⟨u,iu⟩ := intersection V.laws r e
    have vu : Positive V.toSets b μ u :=
      g.valid _ ((filter_cap V.laws pr g vr.1 me iu).mpr ⟨hr,he⟩)
    obtain ⟨d,hd,sd⟩ := rich u vu.1 (fun i h => ((iu i).mp h).2)
      (mt (null_iff pr vu.1).mp vu.2)
    obtain ⟨md,nz⟩ := (hP d).mp hd
    have mb := ((hD d).mp md).1
    exact (no d ⟨⟨mb,mt (null_iff pr mb).mpr nz⟩,vr,
      agrees_sub V.laws pr (fun i h => ((iu i).mp (sd i h)).1)⟩ md).elim
  · rintro ⟨n,hn,hg⟩
    exact lift_event V.laws pr g hg me (agrees_sub V.laws pr (sub n hn))


/-- The countable bit support projects to an internally coded sequence
of rows of the original index set. Unused slots take a specified value. -/
def ListedRows (V : ZFCModel.{0}) (k s : V.obj) : Prop :=
  (k = V.empty → s = V.empty) ∧
  ∀ pad, V.mem pad k → ∃ l, V.Map l V.omega k ∧
    (∀ i m, V.mem (V.ordered i m) s → ∃ n, V.mem n V.omega ∧ V.app l n = i) ∧
    ∀ n, V.mem n V.omega → V.app l n = pad ∨
      ∃ m, V.mem m V.omega ∧ V.mem (V.ordered (V.app l n) m) s

theorem list_rows {s : V.obj} (cart : ProdSet V.toSets k V.omega j)
    (sj : V.sub s j) (sm : V.AtMost s V.omega) : ListedRows V k s := by
  constructor
  · intro hk
    apply V.laws.ext
    intro u
    refine ⟨fun hu => ?_,fun h => (V.laws.empty_spec _ h).elim⟩
    obtain ⟨i,_,hi,_⟩ := (cart _).mp (sj _ hu)
    exact (V.laws.empty_spec i (hk ▸ hi)).elim
  intro pad hp
  obtain ⟨h,mh,inj⟩ := sm
  obtain ⟨R,hR⟩ := V.relate V.omega k (push s (push h (V.env pad)))
    (fun z =>
      (∀ u i m, V.mem u (z 2) → V.atPair (z 3) u (z 0) →
        u = V.ordered i m → z 1 = i) ∧
      ((¬ ∃ u, V.mem u (z 2) ∧ V.atPair (z 3) u (z 0)) → z 1 = z 4))
    (by int16410)
  obtain ⟨l,ml,hl⟩ := select hR (by
    intro n _
    by_cases ex : ∃ u, V.mem u s ∧ V.atPair h u n
    · obtain ⟨u,mu,hu⟩ := ex
      obtain ⟨i,m,mi,_,eq⟩ := (cart _).mp (sj u mu)
      refine ⟨i,mi,?_,fun no => (no ⟨u,mu,hu⟩).elim⟩
      intro v a b mv hv he
      have uv := inj u v mu mv ((map_at mh hu).trans (map_at mh hv).symm)
      exact (ordered_inj (M := V) (eq.symm.trans (uv.trans he))).1
    · exact ⟨pad,hp,fun u _ _ mu hu _ => (ex ⟨u,mu,hu⟩).elim,fun _ => rfl⟩)
  refine ⟨l,ml,?_,?_⟩
  · intro i m hi
    have hn := mh.2 _ hi
    exact ⟨_,hn.1,(hl _ hn.1).1 _ _ _ hi hn.2 rfl⟩
  intro n hn
  by_cases ex : ∃ u, V.mem u s ∧ V.atPair h u n
  · obtain ⟨u,mu,hu⟩ := ex
    obtain ⟨i,m,_,mm,eq⟩ := (cart _).mp (sj u mu)
    have e : V.app l n = i := (hl n hn).1 _ _ _ mu hu eq
    rw [e]
    exact .inr ⟨m,mm,eq ▸ mu⟩
  · exact .inl ((hl n hn).2 ex)

/-- Equality of all bits on s suffices for literal agreement of the
projected arrays. This statement is entirely in the ground model. -/
theorem same_projection {s y c r u v : V.obj} (cut : Algebra V s y c)
    (mr : Meas V.toSets x b y c r) (rr : Restricts V x s r)
    (hu : V.mem u x) (hv : V.mem v x)
    (agree : ∀ i, V.mem i s → V.app u i = V.app v i) : V.app r u = V.app r v := by
  have mu := (cut.1 _).mp (mr.1.2 _ hu).1
  have mv := (cut.1 _).mp (mr.1.2 _ hv).1
  have eq (i) (hi : V.mem i s) : V.app (V.app r u) i = V.app (V.app r v) i :=
    (rr u hu i hi).trans ((agree i hi).trans (rr v hv i hi).symm)
  apply V.laws.ext
  intro a
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mu.1 a h
    rw [eq i hi]
    exact (mv.2 _ hi).2
  · intro h
    obtain ⟨i,hi,rfl⟩ := mv.1 a h
    rw [← eq i hi]
    exact (mu.2 _ hi).2

variable (fair : FairProduct V.toSets k j x b μ)
    (A : Presentation (randomOrder V.laws fair.2.2.2.1))

/-- All cuts use the same p, name and presentation. The existential
coordinate factor is chosen before any generic is supplied. -/
def Bank (p τ q f : V.obj) : Prop :=
  V.Map f V.omega b ∧
  (∀ n, V.mem n V.omega →
    ∃ D, Family V A.carrier A.edges p τ (V.app q n) D ∧
      Representative V b μ V.empty p D (V.app f n) ∧
      (∀ d, V.mem d D → Stronger V.toSets μ d (V.app f n)) ∧
      (∀ c, V.mem c b → (∀ d, V.mem d D → Stronger V.toSets μ d c) →
        Stronger V.toSets μ (V.app f n) c) ∧
      (V.app μ (V.app f n) = V.empty ↔ D = V.empty)) ∧
  ∃ s y c r h d e, V.sub s j ∧ V.AtMost s V.omega ∧ Algebra V s y c ∧
    Meas V.toSets x b y c r ∧ Restricts V x s r ∧ V.Map h V.omega c ∧
    (∀ n, V.mem n V.omega → Pre V.toSets x r (V.app h n) (V.app f n)) ∧
    V.mem d c ∧ UnionSeq V.toSets h d ∧ V.mem e b ∧ UnionSeq V.toSets f e ∧
    Pre V.toSets x r d e ∧ ListedRows V k s ∧
    (∀ u v, V.mem u x → V.mem v x → (∀ i, V.mem i s → V.app u i = V.app v i) →
      (∀ n, V.mem n V.omega → (V.mem u (V.app f n) ↔ V.mem v (V.app f n))) ∧
      (V.mem u e ↔ V.mem v e)) ∧
    ∀ {G : Set V.obj} (g : Generic (randomOrder V.laws fair.2.2.2.1) G), p ∈ G →
      let T := extension A g
      let O := randomOver fair A g
      O.bits = j ∧ O.space = x ∧ O.events = b ∧ O.ν = μ ∧
      O.old = check A g ∧ O.G = filterObj A g ∧
      T.mem (O.old p) O.G ∧ T.Val O.G (O.old τ) (g.name τ) ∧
      (∀ n, V.mem n V.omega →
        (V.app f n ∈ G ↔ T.mem (check A g (V.app q n)) (g.name τ)) ∧
        (T.mem (O.old (V.app f n)) O.G ↔ T.mem (O.old (V.app q n)) (g.name τ))) ∧
      (T.mem (O.old e) O.G ↔ ∃ n, V.mem n V.omega ∧
        T.mem (O.old (V.app q n)) (g.name τ))

theorem read_bank (hp : Positive V.toSets b μ p) (τ : V.obj) (hq : V.Map q V.omega Q) :
    ∃ f, Bank fair A p τ q f := by
  have alg : Algebra V j x b := ⟨fair.2.1,fair.2.2.1⟩
  have pr := fair.2.2.2.1
  obtain ⟨f,mf,sel⟩ := assemble alg pr A hp τ hq
  refine ⟨f,mf,?_,?_⟩
  · intro n hn
    obtain ⟨D,hD,he⟩ := sel n hn
    have hd := family_down A hD
    exact ⟨D,hD,he,fun _ m => upper pr hd he m,fun _ m => least pr hd he m,
      null_iff_empty pr hd he⟩
  obtain ⟨s,y,c,r,h,d,e,sj,sm,ay,mr,rr,mh,pre,md,ud,me,ue,pe⟩ := sequence_readout alg mf
  refine ⟨s,y,c,r,h,d,e,sj,sm,ay,mr,rr,mh,pre,md,ud,me,ue,pe,list_rows fair.1 sj sm,?_,?_⟩
  · intro u v hu hv agree
    have eq := same_projection ay mr rr hu hv agree
    constructor
    · intro n hn
      rw [pre n hn u,pre n hn v,eq,and_iff_right hu,and_iff_right hv]
    · rw [pe u,pe v,eq,and_iff_right hu,and_iff_right hv]
  intro G g gp
  have read (n) (hn : V.mem n V.omega) :
      V.app f n ∈ G ↔ (extension A g).mem (check A g (V.app q n)) (g.name τ) := by
    obtain ⟨D,hD,he⟩ := sel n hn
    exact represented_truth A hD he g gp
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,(in_filter A g p).mpr gp,
    (extension_spec A g).2.2.2.2.1 τ,
    fun n hn => ⟨read n hn,(in_filter A g _).trans (read n hn)⟩,?_⟩
  apply ((in_filter A g e).trans (union_truth alg pr mf ue g)).trans
  exact exists_congr fun n => and_congr_right (read n)

/-- The code set is exactly the internal positive ratios. A single index
for each code works for every generic below p. This reads membership;
it makes no assertion that an arbitrary name denotes a real. -/
theorem positive_ratio_reader (hp : Positive V.toSets b μ p) (τ : V.obj) :
    ∃ Q q f, RatioCodes V Q q ∧ Bank fair A p τ q f ∧
      ∀ z, PosRat V.toSets z → ∃ n, V.mem n V.omega ∧ V.app q n = z ∧
        ∀ {G : Set V.obj} (g : Generic (randomOrder V.laws fair.2.2.2.1) G), p ∈ G →
          (V.app f n ∈ G ↔ (extension A g).mem (check A g z) (g.name τ)) ∧
          ((extension A g).mem ((randomOver fair A g).old (V.app f n))
            (randomOver fair A g).G ↔
            (extension A g).mem ((randomOver fair A g).old z) (g.name τ)) := by
  obtain ⟨Q,q,hq⟩ := ratio_codes V
  obtain ⟨f,hf⟩ := read_bank fair A hp τ hq.2.1
  refine ⟨Q,q,f,hq,hf,?_⟩
  intro z hz
  obtain ⟨n,hn,rfl⟩ := hq.2.2 _ ((hq.1 _).mpr hz)
  refine ⟨n,hn,rfl,?_⟩
  intro G g gp
  obtain ⟨D,hD,he,_⟩ := hf.2.1 n hn
  have read := represented_truth A hD he g gp
  exact ⟨read,(in_filter A g _).trans read⟩

/-- A presentation exists without external countability. The last clause
uses external countability only to exhibit a compatible generic. -/
theorem realized_reader (hp : Positive V.toSets b μ p) (τ : V.obj) :
    ∃ A : Presentation (randomOrder V.laws fair.2.2.2.1),
      ∃ Q q f, RatioCodes V Q q ∧ Bank fair A p τ q f ∧
        (Countable V.obj → ∃ G, ∃ g : Generic (randomOrder V.laws fair.2.2.2.1) G,
          p ∈ G ∧ Countable (extension A g).obj ∧
          (extension A g).mem ((randomOver fair A g).old p) (randomOver fair A g).G) := by
  obtain ⟨A⟩ := random_code (V := V) fair.2.2.2.1
  obtain ⟨Q,q,f,hq,hf,_⟩ := positive_ratio_reader fair A hp τ
  refine ⟨A,Q,q,f,hq,hf,?_⟩
  intro ct
  obtain ⟨G,g,gp⟩ := generate (randomOrder V.laws fair.2.2.2.1) hp
  exact ⟨G,g,gp,extension_countable A g,(in_filter A g _).mpr gp⟩

end IU11122
