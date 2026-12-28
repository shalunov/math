import IU11121RowsInverseProbe
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def Essential (V : ZFCModel.{0}) (d ν A S : V.obj) :=
  ∀ t, V.mem t d → V.sub t S → Disjoint V.toSets t A → V.app ν t = V.empty

theorem essential_graph (law : Law V i b μ p d ρ) (pr : Probability V.toSets p d ν)
    (mar : FirstMarginal V.toSets b i μ ν) (tr : NullTraces V i b μ i b A)
    (ms : V.mem S d) (ess : Essential V d ν A S) (mg : Meas V.toSets i b i b g) :
    ∃ v, V.mem v d ∧ V.app ν v = V.empty ∧
      ∀ x, V.mem x i → V.atPair S x (V.app g x) → V.atPair v x (V.app g x) := by
  obtain ⟨u,mu,zu,off⟩ := tr _ mg
  obtain ⟨w,cw,ew⟩ := mar _ mu
  have mw := law.2.1.2.2.1 w ⟨_,_,mu,law.1.2.1.1.2.1,cw⟩
  obtain ⟨B,mB,read⟩ := borel_graph law.1.1 (interval_standard law.1) law.2.1 mg
  have al := sigma_field pr.1
  have m := inO al (inM al ms mB) mw
  have z := ess _ m (fun _ h => ((onM _ _ _ _).mp ((onO _ _ _ _).mp h).1).1) (by
    intro t h
    obtain ⟨k,n⟩ := (onO _ _ _ _).mp h
    obtain ⟨l,r⟩ := (onM _ _ _ _).mp k
    obtain ⟨x,y,mx,my,rfl⟩ := (law.2.1.1 _).mp (event_subset pr.1 ms _ l)
    have eq := (read _ _ mx my).mp r
    rw [← eq]
    exact off x mx fun k => n ((prod_mem cw).mpr ⟨k,my⟩))
  refine ⟨_,inJ al m mw,IU11122.null_patch_step pr m mw (inJ al m mw) (onJ _ _ _) z
    (ew.trans zu),?_⟩
  intro x mx h
  apply (onJ _ _ _ _).mpr
  by_cases yes : V.atPair w x (V.app g x)
  · exact .inr yes
  exact .inl ((onO _ _ _ _).mpr ⟨(onM _ _ _ _).mpr
    ⟨h,(read _ _ mx (mg.1.2 _ mx).1).mpr rfl⟩,yes⟩)

theorem null_probes (law : Law V i b μ p d ρ) (pr : Probability V.toSets p d ν)
    (mar : FirstMarginal V.toSets b i μ ν) (tr : NullTraces V i b μ i b A)
    (ms : V.mem S d) (ess : Essential V d ν A S) (mT : Meas V.toSets p d i b T)
    (base : RayBase V i H) :
    ∃ Z, V.mem Z d ∧ V.app ν Z = V.empty ∧
      ∀ x r, V.mem x i → V.mem r H → V.atPair S x (V.app T (V.ordered x r)) →
        V.atPair Z x (V.app T (V.ordered x r)) := by
  obtain ⟨R,hR⟩ := V.relate H d (push ν (push V.empty (push i (push T (V.env S)))))
    (fun v => V.atPair (v 2) (v 1) (v 3) ∧
      ∀ x y z, V.mem x (v 4) → z = V.ordered x (v 0) → V.atPair (v 5) z y →
        V.atPair (v 6) x y → V.atPair (v 1) x y) (by sets16410)
  obtain ⟨F,mF,ev⟩ := select hR (by
    intro r mr
    obtain ⟨u,mu,ru⟩ := horizontal law.1.1 law.2.1 (base.1 _ mr)
    obtain ⟨g,mg,rg⟩ := measurable_follow mu mT
    obtain ⟨v,mv,zv,hit⟩ := essential_graph law pr mar tr ms ess mg
    have zero := ((probability_charge pr).1.2 _ mv).2
    rw [zv] at zero
    refine ⟨_,mv,zero,?_⟩
    intro x y z mx eq ty
    change z = V.ordered x r at eq
    change V.atPair T z y at ty
    have h := hit _ mx
    rw [rg _ mx,ru _ mx,← eq,map_at mT.1 ty] at h
    exact h)
  obtain ⟨Z,mZ,un,zZ⟩ := null_cup pr base.2.1 mF fun _ m => map_at (probability_charge pr).1 (ev _ m).1
  exact ⟨_,mZ,zZ,fun x r mx mr h => (un _).mpr ⟨_,mr,(ev _ mr).2 _ _ _ mx rfl
    (mT.1.2 _ ((prod_mem law.2.1.1).mpr ⟨mx,base.1 _ mr⟩)).2 h⟩⟩

end
end IU11121.Spectra.FreshRows
