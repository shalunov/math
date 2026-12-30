import IU13BMountPatternStock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Frame.Uniform IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Pattern
set_option maxHeartbeats 37000000
set_option maxRecDepth 16000
variable {V : ZFCModel.{0}} {P Raw k X F N Var Global : V.obj}
variable {T T' : V.obj → V.obj → V.obj → Prop} {D D' : V.obj → Prop}
/-- The RankClock uniform row construction, strengthened over dictionary changes. -/
theorem falsity (R : Stock V P Raw k X F N Var Global) :
    Single V Raw k X F N (fun _ _ _ => False) (fun _ => False) := by
  intro e n p
  have z : Rule5.Frame.Row V e n (fun _ _ => False) :=
    fun _ _ => ⟨fun a => not_self V _ (p.2.2 _ _ _ a),False.elim⟩
  have h : Rule5.Frame.Program V Raw k e (V.succ n) :=
    ⟨V.laws.infinity.1.2 _ p.1,p.2.1,fun _ _ _ a => succ_sub V n _ (p.2.2 _ _ _ a)⟩
  refine ⟨e,_,n,h,succ_sub V _,fun _ _ _ _ => Iff.rfl,succ_here V _,?_⟩
  intro E l u v U S us dct dn
  obtain ⟨t,f⟩ := ((R.book dct dn).rows U S us).bot E n (Rule5.Frame.root R.sy R.ident u p.1)
    (fun a j => (v _ (succ_here V n) a j).trans (z a j))
  exact ⟨fun _ m => ⟨t _ m,False.elim⟩,f⟩

theorem atomic (R : Stock V P Raw k X F N Var Global)
    {v w : V.obj → V.obj → V.obj} (a : Addr V Var N Global v D)
    (b : Addr V Var N Global w D') (eq : Bool) :
    Single V Raw k X F N (fun r _ g => if eq then v r g = w r g else V.mem (v r g) (w r g))
      (fun j => D j ∨ D' j) := by
  obtain ⟨x,xw,rx,fx⟩ := a
  obtain ⟨y,yw,ry,fy⟩ := b
  intro e n p
  let i := if eq then 0 else 2
  let j := if eq then 1 else 3
  have mask : V.mem (V.pair (tag V i) (tag V j)) (masks V) := by
    unfold i j
    cases eq
    · exact (literal_masks V).2.2.1
    · exact (literal_masks V).2.1
  have ne : i ≠ j := by unfold i j; cases eq <;> decide
  have hi : i < 5 := by unfold i; cases eq <;> decide
  have hj : j < 5 := by unfold j; cases eq <;> decide
  obtain ⟨a,r,ext,row⟩ := Rule5.Frame.append R.sy R.ident p (tag_nat V i) (tag_nat V j) xw yw mask
    (fun h => (ne (tag_inj h)).elim) (fun h => (small_tag hi h).elim)
    (fun h => (small_tag hj h).elim)
  refine ⟨a,_,n,r,succ_sub V n,ext,succ_here V n,?_⟩
  intro E l u z U S us dct dn
  obtain ⟨t,f⟩ := ((R.book dct dn).rows U S us).atom E n x y eq (Rule5.Frame.root R.sy R.ident u p.1)
    (fun t d => (z _ (succ_here V n) t d).trans (row t d))
  refine ⟨fun g gm => (t g gm).trans ?_,fun d dw h =>
    (f d dw h).elim (fun q => .inl (fx d dw q)) (fun q => .inr (fy d dw q))⟩
  constructor
  · rintro ⟨u,v',hu,hv,e⟩
    rwa [(rx _ dn _ _ gm _).mp hu,(ry _ dn _ _ gm _).mp hv] at e
  exact fun h => ⟨_,_,(rx _ dn _ _ gm _).mpr rfl,(ry _ dn _ _ gm _).mpr rfl,h⟩

theorem implies (R : Stock V P Raw k X F N Var Global)
    (a : Single V Raw k X F N T D) (b : Single V Raw k X F N T' D') :
    Single V Raw k X F N (fun r U g => T r U g → T' r U g) (fun j => D j ∨ D' j) := by
  intro e n p
  obtain ⟨A,m,i,am,nm,ea,im,ra⟩ := a e n p
  obtain ⟨B,u,j,bu,mu,ab,ju,rb⟩ := b A m am
  have iu := mu _ im
  obtain ⟨C,c,bc,row⟩ := Rule5.Frame.append R.sy R.ident bu (tag_nat V 5) (tag_nat V 6)
    (V.omega_ord.1 _ bu.1 _ iu) (V.omega_ord.1 _ bu.1 _ ju) (literal_masks V).2.2.2.1
    (fun eq => (absurd (tag_inj eq) (by decide))) (fun _ => iu) (fun _ => ju)
  refine ⟨C,_,u,c,fun _ z => succ_sub V _ _ (mu _ (nm _ z)),
    extend_twice nm ea (extend_twice mu ab bc),succ_here V _,?_⟩
  intro E l g x U S us dct dn
  obtain ⟨t,f⟩ := ((R.book dct dn).rows U S us).imp E u i j (Rule5.Frame.root R.sy R.ident g bu.1)
    (fun s d => (x _ (succ_here V u) s d).trans (row s d))
  have be := extend_twice (succ_sub V _) bc x
  obtain ⟨t1,f1⟩ := ra E l g (extend_twice mu ab be) U S us dct dn
  obtain ⟨t2,f2⟩ := rb E l g be U S us dct dn
  exact ⟨fun _ gm => (t _ gm).trans (imp_congr (t1 _ gm) (t2 _ gm)),fun d dw h =>
    (f d dw h).elim (fun q => .inl (f1 d dw q)) (fun q => .inr (f2 d dw q))⟩

theorem universal (R : Stock V P Raw k X F N Var Global)
    (a : Single V Raw k X F N T D) :
    Single V Raw k X F N
      (fun r U g => ∀ x, V.mem x U → ∃ f, V.Map f V.omega U ∧ Shift V g f x ∧ T r U f)
      (fun j => D (V.succ j)) := by
  intro e n p
  obtain ⟨A,m,i,am,nm,ea,im,ra⟩ := a e n p
  have iw := V.omega_ord.1 _ am.1 _ im
  obtain ⟨B,c,ab,row⟩ := Rule5.Frame.append R.sy R.ident am (tag_nat V 7) (tag_nat V 7)
    iw iw (literal_masks V).2.2.2.2 (fun _ => rfl) (fun _ => im) (fun _ => im)
  refine ⟨B,_,m,c,fun _ z => succ_sub V _ _ (nm _ z),extend_twice nm ea ab,succ_here V _,?_⟩
  intro E l g x U S us dct dn
  obtain ⟨t,f⟩ := ((R.book dct dn).rows U S us).all E m i (Rule5.Frame.root R.sy R.ident g am.1)
    (fun s d => (x _ (succ_here V m) s d).trans (row s d))
  obtain ⟨t1,f1⟩ := ra E l g (extend_twice (succ_sub V _) ab x) U S us dct dn
  refine ⟨fun _ gm => (t _ gm).trans ?_,fun d dw h => f1 _ (V.laws.infinity.1.2 _ dw) (f d dw h)⟩
  exact forall_congr' (fun _ => imp_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun fm => and_congr_right fun _ => t1 _ fm)



end Arena.Policies.NodeCode.Pattern
end IU13B1.Neeman
