import IU11121RowsChain
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem interval_cut (int : Interval V.toSets i) (mx : V.mem x i) : Cut V.toSets x :=
  (int.choose_spec.2 x |>.mp mx).1

theorem interval_positive (int : Interval V.toSets i) (mx : V.mem x i) : x ≠ V.empty :=
  (int.choose_spec.2 x |>.mp mx).2.1

theorem strict_left (h : LT V.toSets x y) (s : V.sub y z) : LT V.toSets x z :=
  ⟨fun _ m => s _ (h.1 _ m),fun e => h.2 (sub_eq (V := V) h.1 fun _ m => e.symm ▸ s _ m)⟩

theorem strict_right (h : V.sub x y) (s : LT V.toSets y z) : LT V.toSets x z :=
  ⟨fun _ m => s.1 _ (h _ m),fun e => s.2 (sub_eq (V := V) s.1 fun _ m => h _ (e.symm ▸ m))⟩

theorem strict_no (h : LT V.toSets x y) : ¬ V.sub y x :=
  fun s => h.2 (sub_eq (V := V) h.1 s)

def RayBase (V : ZFCModel.{0}) (i H : V.obj) :=
  V.sub H i ∧ V.AtMost H V.omega ∧
  ∀ x, V.mem x i → ∀ q, V.mem q x → ∃ d, V.mem d H ∧ V.mem q d ∧ LT V.toSets d x

theorem ray_base (int : Interval V.toSets i) : ∃ H, RayBase V i H := by
  obtain ⟨Q,sq⟩ := V.cartesian V.omega V.omega
  obtain ⟨r,hr⟩ := V.relate i Q (V.env V.empty)
    (fun s => IsThreshold V (s 1) (s 0)) (by
      unfold IsThreshold
      repeat' first | apply dLow | apply D.some | apply D.both |
        apply D.orderedEq | apply D.every | apply D.iff | apply D.atom)
  obtain ⟨H,hH⟩ := V.cut i (push r (V.env Q))
    (fun s => ∃ q, V.mem q (s 2) ∧ V.atPair (s 1) (s 0) q) (by sets16410)
  have sub : V.sub H i := fun _ m => ((hH _).mp m).1
  refine ⟨H,sub,?_,?_⟩
  · obtain ⟨T,ht⟩ := V.relate H Q (V.env r) (fun s => V.atPair (s 2) (s 0) (s 1)) (by sets16410)
    refine ZFCModel.trans (disjoint_codes ht (fun _ m => ((hH _).mp m).2) ?_) (V.omega_square sq)
    exact fun _ _ _ ma mb mq h k =>
      threshold_unique ((hr.2 _ _ (sub _ ma) mq).mp h) ((hr.2 _ _ (sub _ mb) mq).mp k)
  intro x mx q mq
  have cx := interval_cut int mx
  obtain ⟨pq,r,mr,qr⟩ := cx.2.1 q mq
  obtain ⟨a,b,ha,hb,rfl⟩ := read_pos (cx.2.1 _ mr).1
  obtain ⟨d,wt⟩ := low_set a b
  have sd : V.sub d x := fun z h => cx.2.2 z _ ((wt z).mp h).1 mr ((wt z).mp h).2
  have dx : LT V.toSets d x := ⟨sd,fun e =>
    lt_irrefl _ ((frac_lt hb hb).mp ((wt _).mp (e.symm ▸ mr)).2)⟩
  have md := (int.choose_spec.2 d).mpr ⟨weight_cut hb wt,weight_pos ha hb wt,
    strict_right sd ((int.choose_spec.2 _).mp mx).2.2⟩
  have m : V.mem (frac a b) Q := (sq _).mpr ⟨_,_,a.num,b.num,rfl⟩
  exact ⟨d,(hH _).mpr ⟨md,_,m,(hr.2 _ _ md m).mpr ⟨_,_,rfl,wt⟩⟩,(wt q).mpr ⟨pq,qr⟩,dx⟩

theorem base_below (int : Interval V.toSets i) (base : RayBase V i h) (mx : V.mem x i) :
    ∃ d, V.mem d h ∧ LT V.toSets d x := by
  obtain ⟨_,_,hit⟩ := threshold_inside (interval_cut int mx) (interval_positive int mx)
  obtain ⟨d,md,_,dx⟩ := base.2.2 x mx _ hit
  exact ⟨d,md,dx⟩

theorem base_between (int : Interval V.toSets i) (base : RayBase V i h)
    (mx : V.mem x i) (my : V.mem y i) (lt : LT V.toSets x y) :
    ∃ d, V.mem d h ∧ LT V.toSets x d ∧ LT V.toSets d y := by
  have cx := interval_cut int mx
  obtain ⟨q,mq,no⟩ := (cut_strict cx (interval_cut int my)).mp lt
  obtain ⟨d,md,hit,dy⟩ := base.2.2 y my q mq
  exact ⟨d,md,(cut_strict cx (interval_cut int (base.1 d md))).mpr ⟨q,hit,no⟩,dy⟩

theorem interval_full (bi : BorelI V.toSets i b) (pr : Probability V.toSets y c μ) :
    ∀ x, V.mem x i ↔ Cut V.toSets x ∧ x ≠ V.empty ∧ LT V.toSets x (V.app μ y) := by
  obtain ⟨o,ho,h⟩ := bi.1
  rwa [← same_unit ho pr.2.2.2.2.1]

theorem base_above (l : Leb V.toSets i b μ) (base : RayBase V i h) (mx : V.mem x i) :
    ∃ d, V.mem d h ∧ LT V.toSets x d := by
  have ht := interval_full l.1 l.2.1
  have ct := l.2.1.2.2.1 _ l.2.1.1.2.1
  obtain ⟨cx,_,lt⟩ := (ht _).mp mx
  obtain ⟨q,hq,no⟩ := (cut_strict cx ct).mp lt
  obtain ⟨pq,r,mr,qr⟩ := ct.2.1 q hq
  obtain ⟨a,b,ha,hb,rfl⟩ := read_pos (ct.2.1 _ mr).1
  obtain ⟨d,wt⟩ := low_set a b
  have sd : V.sub d (V.app μ i) := fun z m => ct.2.2 z _ ((wt z).mp m).1 mr ((wt z).mp m).2
  have md := (ht _).mpr ⟨weight_cut hb wt,weight_pos ha hb wt,sd,fun e =>
    lt_irrefl _ ((frac_lt hb hb).mp ((wt _).mp (e.symm ▸ mr)).2)⟩
  obtain ⟨z,mz,xz,_⟩ := base_between l.1.1 base mx md
    ((cut_strict cx (weight_cut hb wt)).mpr ⟨q,(wt q).mpr ⟨pq,qr⟩,no⟩)
  exact ⟨z,mz,xz⟩

theorem composite (mf : V.Map f i j) (mg : V.Map g j k) :
    ∃ p, V.Map p i k ∧ ∀ n, V.mem n i → V.app p n = V.app g (V.app f n) := by
  obtain ⟨r,hr⟩ := V.relate i k (push f (V.env g))
    (fun z => ∃ a, V.atPair (z 2) (z 0) a ∧ V.atPair (z 3) a (z 1)) (by sets16410)
  obtain ⟨p,mp,ev⟩ := select hr (fun n mn =>
    ⟨_,(mg.2 _ (mf.2 _ mn).1).1,_,(mf.2 _ mn).2,(mg.2 _ (mf.2 _ mn).1).2⟩)
  refine ⟨_,mp,?_⟩
  intro n mn
  obtain ⟨a,e,h⟩ := ev _ mn
  change V.atPair f n a at e
  rw [map_at mf e]
  exact (map_at mg h).symm

theorem chain_cover {H : V.obj} {P : V.obj → V.obj → Prop}
    (pr : Probability V.toSets y c μ) (sm : V.AtMost H V.omega) (ne : ∃ d, V.mem d H)
    (rel : V.Rel H c r P) (all : ∀ d, V.mem d H → ∃ e, V.mem e c ∧ P d e)
    (chain : ∀ d t a b, V.mem d H → V.mem t H → P d a → P t b → V.sub a b ∨ V.sub b a)
    (uniq : ∀ d a b, V.mem d H → P d a → P d b → a = b)
    (cover : ∀ z, V.mem z a ↔ ∃ d, V.mem d H ∧ ∀ e, P d e → V.mem z e)
    (hit : V.mem q (V.app μ a)) : ∃ d e, V.mem d H ∧ V.mem e c ∧ P d e ∧ V.mem q (V.app μ e) := by
  obtain ⟨g,mg,sel⟩ := select rel all
  obtain ⟨f,mf,of'⟩ := onto_of_small sm ne
  obtain ⟨p,mp,ev⟩ := composite mf mg
  have read (n) (mn : V.mem n V.omega) : P (V.app f n) (V.app p n) := by
    rw [ev _ mn]
    exact sel _ (mf.2 _ mn).1
  have un : UnionSeq V.toSets p a := by
    intro z
    rw [cover]
    constructor
    · rintro ⟨d,md,h⟩
      obtain ⟨n,mn,rfl⟩ := of' _ md
      exact ⟨_,mn,h _ (read _ mn)⟩
    rintro ⟨n,mn,h⟩
    refine ⟨_,(mf.2 _ mn).1,?_⟩
    intro e he
    exact (uniq _ _ _ (mf.2 _ mn).1 (read _ mn) he) ▸ h
  obtain ⟨n,mn,hit'⟩ := chain_read pr mp (fun i j mi mj =>
    chain _ _ _ _ (mf.2 _ mi).1 (mf.2 _ mj).1 (read _ mi) (read _ mj)) un hit
  exact ⟨_,_,(mf.2 _ mn).1,(mp.2 _ mn).1,read _ mn,hit'⟩

end
end IU11121.Spectra.FreshRows
