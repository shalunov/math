import IU11121RowsDigitRead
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


theorem same_product_set (h : ProdSet V.toSets a b u) (h' : ProdSet V.toSets a b v) : u = v :=
  V.laws.ext _ _ fun z => (h z).trans (h' z).symm

theorem right_dynkin (sig : Sigma V.toSets i b)
    (dyn : Dynkin V p d D) (whole : ∃ z, V.mem z D ∧ ProdSet V.toSets a i z) :
    ∃ E, Dynkin V i b E ∧ ∀ v, V.mem v E ↔ V.mem v b ∧ ∃ z, V.mem z D ∧ ProdSet V.toSets a v z := by
  obtain ⟨E,hE⟩ := V.cut b (push D (V.env a))
    (fun s => ∃ z, V.mem z (s 1) ∧ ProdSet V.toSets (s 2) (s 0) z) (by unfold ProdSet;sets16410)
  have read (v) : V.mem v E ↔ V.mem v b ∧ ∃ z, V.mem z D ∧ ProdSet V.toSets a v z := hE v
  have sub : V.sub E b := fun _ m => ((read _).mp m).1
  refine ⟨E,⟨sub,(read _).mpr ⟨sig.2.1,whole⟩,?_,?_⟩,read⟩
  · intro v w t mv mw inc dif
    obtain ⟨vb,V₀,mv',hv⟩ := (read _).mp mv
    obtain ⟨wb,W₀,mw',hw⟩ := (read _).mp mw
    have sub' : V.sub W₀ V₀ := by
      intro z m
      obtain ⟨x,y,mx,my,rfl⟩ := (hw _).mp m
      exact (prod_mem hv).mpr ⟨mx,inc _ my⟩
    refine (read _).mpr ⟨sig.2.2.1 _ _ _ vb wb dif,_,
      dyn.2.2.1 _ _ _ mv' mw' sub' (onO _ _ _),?_⟩
    intro z
    rw [onO]
    constructor
    · rintro ⟨k,no⟩
      obtain ⟨x,y,mx,my,rfl⟩ := (hv _).mp k
      exact ⟨x,y,mx,(dif _).mpr ⟨my,fun m => no ((prod_mem hw).mpr ⟨mx,m⟩)⟩,rfl⟩
    rintro ⟨x,y,mx,my,rfl⟩
    obtain ⟨k,no⟩ := (dif _).mp my
    exact ⟨(prod_mem hv).mpr ⟨mx,k⟩,fun m => no ((prod_mem hw).mp m).2⟩
  intro f t mf inc un
  obtain ⟨r,hr⟩ := V.relate V.omega D (push a (V.env f))
    (fun s => ∃ v, V.atPair (s 3) (s 0) v ∧ ProdSet V.toSets (s 2) v (s 1))
    (by unfold ProdSet;sets16410)
  obtain ⟨g,mg,rg⟩ := select hr (by
    intro n mn
    obtain ⟨u,mu,h⟩ := ((read _).mp (mf.2 _ mn).1).2
    exact ⟨u,mu,_,(mf.2 _ mn).2,h⟩)
  have box (n) (mn : V.mem n V.omega) : ProdSet V.toSets a (V.app f n) (V.app g n) := by
    obtain ⟨v,k,h⟩ := rg n mn
    change V.atPair f n v at k
    rw [map_at mf k]
    exact h
  obtain ⟨s,hs⟩ := V.cartesian a t
  refine (read _).mpr ⟨sig.2.2.2 _ _ (codomain mf sub) un,s,dyn.2.2.2 _ _ mg ?_ ?_,hs⟩
  · intro n mn z m
    obtain ⟨x,y,mx,my,rfl⟩ := (box _ mn _).mp m
    exact (prod_mem (box _ (V.laws.infinity.1.2 _ mn))).mpr ⟨mx,inc _ mn _ my⟩
  intro z
  constructor
  · intro k
    obtain ⟨x,y,mx,my,rfl⟩ := (hs _).mp k
    obtain ⟨n,mn,m⟩ := (un _).mp my
    exact ⟨_,mn,(prod_mem (box _ mn)).mpr ⟨mx,m⟩⟩
  rintro ⟨n,mn,m⟩
  obtain ⟨x,y,mx,my,rfl⟩ := (box _ mn _).mp m
  exact (prod_mem hs).mpr ⟨mx,(un _).mpr ⟨_,mn,my⟩⟩

theorem bit_generated (bi : BorelI V.toSets i b) (dyn : Dynkin V i b E)
    (bits : ∀ q, ∃ a, V.mem a E ∧ ∀ x, V.mem x a ↔ V.mem x i ∧ ¬ V.mem q x) : V.sub b E := by
  obtain ⟨s,hs⟩ := V.cut b (V.env i) (fun z => IU11122.SignedRay V (z 1) (z 0))
    (by unfold IU11122.SignedRay;sets16410)
  have gen := interval_rays bi
  have read (a) : V.mem a s ↔ IU11122.SignedRay V i a :=
    (hs _).trans ⟨And.right,fun h => ⟨gen.2.1 _ h,h⟩⟩
  refine dynkin_generated gen read ?_ dyn ?_
  · intro a t u ma mt cap
    obtain ⟨q,hq⟩ := (read _).mp ma
    obtain ⟨r,hr⟩ := (read _).mp mt
    by_cases h : V.sub a t
    · exact (V.laws.ext u a fun z => (cap z).trans (and_iff_left_of_imp (h z))).symm ▸ ma
    have k : V.sub t a := by
      intro z mz
      by_contra no
      obtain ⟨zi,rz⟩ := (hr _).mp mz
      exact h fun x mx => by
        obtain ⟨xi,qx⟩ := (hq _).mp mx
        rcases cut_total (interval_cut bi.1 zi) (interval_cut bi.1 xi) with sub|sub
        · exact (hr _).mpr ⟨xi,sub _ rz⟩
        exact (no ((hq _).mpr ⟨zi,sub _ qx⟩)).elim
    exact (V.laws.ext u t fun z => (cap z).trans (and_iff_right_of_imp (k z))).symm ▸ mt
  intro a ma
  obtain ⟨q,hq⟩ := (read _).mp ma
  obtain ⟨t,mt,ht⟩ := bits q
  apply dyn.2.2.1 _ _ _ dyn.2.1 mt (event_subset bi.2.1 (dyn.1 _ mt))
  intro x
  rw [hq,ht]
  tauto

end
end IU11121.Spectra.FreshRows
