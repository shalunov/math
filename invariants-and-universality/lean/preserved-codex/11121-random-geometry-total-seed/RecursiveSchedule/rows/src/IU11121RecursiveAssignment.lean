import IU11121RecursiveCatalog
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {a₁ i₁ t₁ A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
         {a₂ i₂ t₂ A₂ B₂ C₂ x₂ y₂ v₂ : W'.obj}
variable {z₁ : W.obj} {z₂ : W'.obj}
variable {b₁ μ₁ p₁ d₁ ρ₁ r₁ T₁ U₁ s₁ f₁ e₁ : W.obj}
         {b₂ μ₂ p₂ d₂ ρ₂ r₂ T₂ s₂ f₂ e₂ : W'.obj}

theorem on_rows (ok : OnBits R s Q x₁) (pr : ProdSet V.toSets L V.omega s)
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (lk : V.sub L k) (lm : V.AtMost L V.omega) : RealRows R x₁ L := by
  refine ⟨lk,lm,?_⟩
  intro l W' S p Y sub sp sy
  have e : Y = Q := V.laws.ext _ _ fun z => (sy z).trans (sq z).symm
  subst Y
  refine sp.lower (algebra_of_random R) (algebra_of_random S) ?_ ok
  intro z hz
  obtain ⟨i,n,hi,hn,rfl⟩ := (pr _).mp hz
  exact (prod_mem S.product.1).mpr ⟨sub _ hi,hn⟩

theorem read_support (sq : ProdSet V.toSets V.omega V.omega Q)
    (ct : Catalog R Q T) (cx : Cut W.toSets x₁)
    (name : EvaluatesName W (R.old T) R.G W.omega x₁ (R.old L)) :
    RealRows R x₁ L := by
  obtain ⟨z,q,f,m,rfl,h⟩ := name
  obtain ⟨_,_,hJ,sj⟩ := ct.1
  obtain ⟨d,u,_,_,eq,eu⟩ := components R hJ (lift_sub R sj) m
  obtain rfl := R.inj _ _ eq
  have vu := (lift_edge R _ _ _).mp (show W.atPair (R.old T) (R.old d) (R.old u) from eu.symm ▸ m)
  obtain ⟨lk,lm,a,b,s,rfl,ma,oa,mb,pr,val⟩ := (ct.2 _ _).mp vu
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := W) ((lift_ordered R _ _).symm.trans eu)
  refine on_rows ⟨cut_base sq cx,a,b,ma,oa,mb,?_⟩ pr sq lk lm
  intro n hn
  exact ⟨val _ hn,h _ _ _ ((old_num R _).mpr hn)
    ((lift_edge R _ _ _).mpr (ma.2 _ hn).2) ((lift_edge R _ _ _).mpr (mb.2 _ hn).2)⟩

theorem lift_small (R : RandomOver V W k) (sm : V.AtMost L V.omega) :
    W.AtMost (R.old L) W.omega := by
  obtain ⟨f,mf,inj⟩ := sm
  obtain ⟨m,eq⟩ := lift_map R mf
  rw [lift_omega] at m
  refine ⟨_,m,?_⟩
  intro x y hx hy e
  obtain ⟨a,ma,rfl⟩ := (R.membership _ _).mp hx
  obtain ⟨b,mb,rfl⟩ := (R.membership _ _).mp hy
  rw [eq _ ma,eq _ mb] at e
  exact congrArg _ (inj _ _ ma mb (R.inj _ _ e))

def Assigned {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k) (i F : W.obj) :=
  W.Map F i (R.old (V.power k)) ∧
  ∀ x, W.mem x i → W.sub (W.app F x) (R.old k) ∧ W.AtMost (W.app F x) W.omega ∧
    ∃ L, R.old L = W.app F x ∧ RealRows R x L

theorem assign (all : CodeSupport R) (int : Interval W.toSets i₁) :
    ∃ F, Assigned R i₁ F := by
  obtain ⟨_,_,inside⟩ := int
  obtain ⟨Q,sq⟩ := V.cartesian V.omega V.omega
  obtain ⟨T,ct⟩ := catalog R Q
  obtain ⟨U,hU⟩ := W.relate i₁ (R.old (V.power k)) (push (R.old T) (push R.G (W.env W.omega)))
    (fun z => EvaluatesName W (z 2) (z 3) (z 4) (z 0) (z 1))
    (by unfold EvaluatesName; sets16410)
  obtain ⟨F,mF,val⟩ := select hU (fun _ m => named_real all sq ct ((inside _).mp m).1)
  refine ⟨F,mF,?_⟩
  intro x hx
  obtain ⟨L,_,eq⟩ := (R.membership _ _).mp (mF.2 _ hx).1
  have name : EvaluatesName W (R.old T) R.G W.omega x (W.app F x) := val _ hx
  rw [← eq] at name ⊢
  have rows := read_support sq ct ((inside _).mp hx).1 name
  exact ⟨lift_sub R rows.1,lift_small R rows.2.1,L,rfl,rows⟩

end
end IU11121.Spectra.Recursive
