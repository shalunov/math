import IU13BMountCurrentCheckBits
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.RankClock IU13B1.NativeGstar
namespace Current
variable {Clock Γ k i j m β s u v q e Z Y L N α γ b τ φ σ θ χ : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000
variable {E : ZFCModel.{0}} (ι : Inclusion M E)


open Rule5.HistoryMark (packed_fields_iff)

theorem pack_check {a₀ b₀ c₀ d₀ e₀ f₀ : M.obj} :
    E.mem (PackNode E (ι.j n) (ι.j a₀) (ι.j b₀) (ι.j c₀) (ι.j d₀) (ι.j e₀) (ι.j f₀)) (ι.j T) ↔
      M.mem (PackNode M n a₀ b₀ c₀ d₀ e₀ f₀) T :=
  by simpa only [PackNode,ι.ordered] using (ι.mem (PackNode M n a₀ b₀ c₀ d₀ e₀ f₀) T)

theorem slice_check (clk : GStarBinaryClock M Clock)
    (abc : Alphabet M κ Γ) (fm : M.Map f k Γ) (nw : M.mem n M.omega) (nk : M.sub n k) :
    Slice E (ι.j Clock) E.one (ι.j T) (ι.j κ) (ι.j s) (ι.j f) (ι.j n) ↔
      Slice M Clock M.one T κ s f n := by
  constructor
  · rintro ⟨v,l,r,z,a,x,g,vt,pack,ll,rr,zz,aa,xx,gm,vis,letters⟩
    have back {t : E.obj} (b : E.sub t (ι.j n)) : ∃ y, M.sub y n ∧ ι.j y = t := by
      obtain ⟨y,u,_,e⟩ := inclusion_finite_old ι b (finite_of_le (sub_bound b) (nat_up ι nw))
      exact ⟨_,u,e⟩
    obtain ⟨l₀,hl,rfl⟩ := back ll
    obtain ⟨r₀,hr,rfl⟩ := back rr
    obtain ⟨z₀,hz,rfl⟩ := back zz
    obtain ⟨a₀,ha,rfl⟩ := back aa
    obtain ⟨x₀,hx,rfl⟩ := back xx
    obtain ⟨g₀,hg,rfl⟩ := inclusion_finite_map_old ι nw gm
    rw [packed_fields_iff.mp pack] at vt
    refine ⟨_,_,_,_,_,_,_,(pack_check ι).mp vt,packed_fields_iff.mpr rfl,hl,hr,hz,ha,hx,
      hg,(visible_check ι clk nw).mp vis,?_⟩
    intro i hi
    obtain ⟨w,fw,r⟩ := letters _ ((ι.mem _ _).mpr hi)
    rw [← map_at (lift_map ι fm) fw,lift_app ι fm (nk _ hi)] at r
    obtain ⟨inΓ,atf⟩ := fm.2 _ (nk _ hi)
    exact ⟨_,atf,(digit_check ι abc inΓ).mp r⟩
  rintro ⟨v,l,r,z,a,x,g,vt,pack,ll,rr,zz,aa,xx,gm,vis,letters⟩
  rw [packed_fields_iff.mp pack] at vt
  refine ⟨_,_,_,_,_,_,_,(pack_check ι).mpr vt,packed_fields_iff.mpr rfl,
    sub_image ι ll,sub_image ι rr,sub_image ι zz,sub_image ι aa,sub_image ι xx,lift_map ι gm,
    (visible_check ι clk nw).mpr vis,?_⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := (ι.members _ _).mp hj
  obtain ⟨w,fw,r⟩ := letters _ hi
  exact ⟨_,(ι.graph _ _ _).mpr fw,(digit_check ι abc (pair_domain fm fw).2).mpr r⟩
end Current
end Arena
end IU13B1.Neeman
