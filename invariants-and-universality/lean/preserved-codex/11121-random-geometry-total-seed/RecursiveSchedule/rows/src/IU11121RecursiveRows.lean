import IU11121RecursiveGround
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

open IU11121.Extension IU11121.Forcing IU16410.CohenRealization

def Restrictions {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k) :=
  ∀ l, V.sub l k → V.AtMost l V.omega →
    ∃ (W' : ZFCModel.{0}) (S : RandomOver V W' l) (p : V.obj),
      Subproduct R S p ∧ CodeSupport S ∧ (Countable V.obj → Countable W'.obj)

/-- Prescribe the rows exactly, so forming the restriction cannot
accidentally consume the designated omitted coordinate. -/
theorem prescribed (old : Construction V k j x b c f g)
    (P : Presentation (randomOrder V.laws old.complete.2.2.2.1))
    {G : Set V.obj} (gen : Generic (randomOrder V.laws old.complete.2.2.2.1) G) :
    Restrictions (randomOver old.complete P gen) := by
  intro l lk lm
  obtain ⟨i,y,b',c',f',g',newp⟩ := internal_product V l
  have ij : V.sub i j := by
    intro z m
    obtain ⟨u,v,hu,hv,rfl⟩ := (newp.1 _).mp m
    exact (prod_mem old.1).mpr ⟨lk _ hu,hv⟩
  obtain ⟨h,p,lens,res⟩ := row_lens old.asData.alg newp.asData.alg ij
  obtain ⟨B⟩ := random_code (V := V) newp.complete.2.2.2.1
  have tr := trace_generic old.asData newp.asData lens gen B
  refine ⟨_,randomOver newp.complete B tr,p,⟨lk,lm,ij,
    lens.meas old.asData newp.asData,res,?_⟩,bank_support newp.complete B tr,
    fun _ => extension_countable B tr⟩
  intro a t ma pre
  exact ⟨(lens.law old.asData newp.asData ma pre).2,(in_filter P gen t).trans
    ((trace_accepts (G := G) ma pre).symm.trans (in_filter B tr a).symm)⟩

def Rows (V : ZFCModel.{0}) (k s L : V.obj) :=
  V.sub L k ∧ V.AtMost L V.omega ∧ ∀ i, ProdSet V.toSets L V.omega i → V.sub s i

theorem rows (R : RandomOver V W k) (sj : V.sub s R.bits) (sm : V.AtMost s V.omega) :
    ∃ L, Rows V k s L := by
  obtain ⟨L,h,m,read⟩ := count_rows R.product.1 sj sm
  exact ⟨L,h,m,fun i p => (read i p).1⟩

theorem Rows.into (h : Rows V k s L) (sub : V.sub L l) (S : RandomOver V W' l) :
    V.sub s S.bits := by
  obtain ⟨i,pr⟩ := V.cartesian L V.omega
  intro z hz
  obtain ⟨x,n,m,hn,rfl⟩ := (pr _).mp (h.2.2 _ pr _ hz)
  exact (prod_mem S.product.1).mpr ⟨sub _ m,hn⟩

theorem exact_union (a : V.sub A k) (b : V.sub B k)
    (sa : V.AtMost A V.omega) (sb : V.AtMost B V.omega) :
    ∃ l, V.sub l k ∧ V.AtMost l V.omega ∧ UnionOf V.toSets A B l := by
  obtain ⟨t,_,m,h,g⟩ := Extension.double_bound (V := V) ⟨V.omega_card,.inl rfl⟩ a b sa sb
  obtain ⟨l,hl⟩ := V.cut k (push A (V.env B))
    (fun z => V.mem (z 0) (z 1) ∨ V.mem (z 0) (z 2)) (by sets16410)
  have un : UnionOf V.toSets A B l :=
    fun z => (hl _).trans ⟨And.right,fun e => ⟨e.elim (a _) (b _),e⟩⟩
  exact ⟨l,fun _ x => ((hl _).mp x).1,
    ZFCModel.trans (sub_bound fun z e => ((un z).mp e).elim (h z) (g z)) m,un⟩

end
end IU11121.Spectra.Recursive
