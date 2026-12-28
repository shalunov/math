import IU11121RowsSwap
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


theorem ratio_below (pos : PosRat V.toSets q) :
    ∃ z : Amount V, 0 < z ∧ ¬ V.mem q z.val := by
  obtain ⟨a,b,ap,bp,rfl⟩ := read_pos pos
  obtain ⟨t,wt⟩ := low_set a b
  let k : Amount V := ⟨_,weight_cut bp wt⟩
  exact ⟨k,(amount_nonneg k).lt_of_ne (fun e => weight_pos ap bp wt (congrArg Amount.val e.symm)),
    fun m => lt_irrefl _ ((frac_lt bp bp).mp ((wt _).mp m).2)⟩

theorem exhaust_sequence (sig : Sigma V.toSets p e) (cg : ChargeE V e g)
    (se : V.sub S e) (initial : V.mem V.empty S)
    (step : ∀ u q, V.mem u S → PosRat V.toSets q →
      ∃ v, V.mem v S ∧ V.sub u v ∧ ¬ V.mem q (qty V g (omitE V p v)).val) :
    ∃ F a, V.Map F V.omega e ∧ Inc V.toSets F ∧ UnionSeq V.toSets F a ∧
      (∀ n, V.mem n V.omega → V.mem (V.app F n) S) ∧ qty V g (omitE V p a) = 0 := by
  have al := sigma_field sig
  obtain ⟨Q,f,rq,mf,onto⟩ := IU11122.ratio_codes V
  obtain ⟨J,cJ⟩ := V.cartesian V.omega S
  obtain ⟨r,hr⟩ := V.relate J S (push p (push f (V.env g)))
    (fun s => ∃ n u q a t, s 0 = V.ordered n u ∧ V.atPair (s 3) n q ∧ V.sub u (s 1) ∧
      Diff V.toSets (s 2) (s 1) a ∧ V.atPair (s 4) a t ∧ ¬ V.mem q t)
    (by unfold Diff;sets16410)
  obtain ⟨h,mh,read⟩ := select hr (by
    intro z mz
    obtain ⟨n,u,mn,mu,rfl⟩ := (cJ _).mp mz
    obtain ⟨v,mv,uv,no⟩ := step u (V.app f n) mu ((rq _).mp (mf.2 _ mn).1)
    exact ⟨_,mv,_,_,_,_,_,rfl,(mf.2 _ mn).2,uv,onO _ _ _,
      qty_at cg.1 (inO al al.2.1 (se _ mv)),no⟩)
  obtain ⟨F,mF,_,go⟩ := indexed_step (V := V) cJ mh initial
  have ev (n) (mn : V.mem n V.omega) : V.sub (V.app F n) (V.app F (V.succ n)) ∧
      ¬ V.mem (V.app f n) (qty V g (omitE V p (V.app F (V.succ n)))).val := by
    have mj := (cJ _).mpr ⟨n,_,mn,(mF.2 _ mn).1,rfl⟩
    obtain ⟨k,u,q,a,t,pair,fq,sub,da,gt,no⟩ := read _ mj
    change V.ordered n (V.app F n) = V.ordered k u at pair
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) pair
    rw [go _ mn]
    refine ⟨sub,?_⟩
    change V.atPair f n q at fq
    change V.atPair g a t at gt
    have eq : omitE V p (V.app h (V.ordered n (V.app F n))) = a :=
      V.laws.ext _ _ fun z => (onO _ _ _ _).trans (da z).symm
    rw [eq,qty_val cg.1 (pair_domain cg.1 gt).1,map_at cg.1 gt,map_at mf fq]
    exact no
  have mp : V.Map F V.omega e := ⟨mF.1,fun _ m => ⟨se _ (mF.2 _ m).1,(mF.2 _ m).2⟩⟩
  obtain ⟨a,ma,un⟩ := union_event sig mp
  refine ⟨_,_,mp,fun n m => (ev n m).1,un,fun _ m => (mF.2 _ m).1,amount_eq ?_⟩
  apply V.laws.ext
  intro q
  refine iff_of_false (fun mem => ?_) (V.laws.empty_spec _)
  obtain ⟨n,mn,rfl⟩ := onto q ((rq q).mpr (((qty V g (omitE V p a)).cut.2.1 _ mem).1))
  have ms := V.laws.infinity.1.2 _ mn
  apply (ev n mn).2
  apply charge_le al cg (inO al al.2.1 (mp.2 _ ms).1) (inO al al.2.1 ma) _ _ mem
  intro z m
  obtain ⟨mi,no⟩ := (onO _ _ _ _).mp m
  exact (onO _ _ _ _).mpr ⟨mi,fun h' => no ((un z).mpr ⟨_,ms,h'⟩)⟩

end
end IU11121.Spectra.FreshRows
