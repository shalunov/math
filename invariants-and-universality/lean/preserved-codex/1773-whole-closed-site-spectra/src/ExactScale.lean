import ExactIndex
import ExactCofinality

/-! Choose the first term before constructing any product. A final segment
of a legal row has the full length by minimality of the ground cofinality.
If the bound already holds we keep the input graph literally unchanged. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}} {C : Set (Set.Iic δ)}


theorem rank_code (o : OrdinalSet D) : ord D.rank = D := by
  induction D using ZFSet.inductionOn with
  | _ D ih =>
    ext x
    constructor
    · intro hx
      obtain ⟨a,h,rfl⟩ := element hx
      obtain ⟨y,hy,le⟩ := ZFSet.lt_rank_iff.mp h
      have e := ih y hy (o.sub hy)
      rcases le.eq_or_lt with eq|lt
      · rwa [eq,e]
      exact o.1 _ hy _ (e ▸ order_code.mpr lt)
    · intro hx
      rw [← ih x hx (o.sub hx)]
      exact order_code.mpr (ZFSet.rank_lt_of_mem hx)

def Wide (b L V : ZFSet.{u}) : Prop :=
  ∃ v ∈ L, pair (ord 0) v ∈ V ∧ b ∈ v

theorem limit_positions (o : OrdinalSet D) (hk : k ∈ D) (ls : Listing D D (D \ k) f)
    (hi : i ∈ D) (jD : j ∈ D) (ij : pair i j ∈ f) (lim : Limit i) : Limit j := by
  have lift (x) (xi : x ∈ i) : ∃ y ∈ j, pair x y ∈ f := by
    have xd := o.1 _ hi _ xi
    obtain ⟨y,xy,_⟩ := ls.inject.1.2 _ xd
    exact ⟨y,(ls.strict _ xd _ hi _ (pair_mem_prod.mp (ls.inject.1.1 xy)).2 _ jD xy ij).mp xi,xy⟩
  obtain ⟨x,xi,_⟩ := lim.1
  obtain ⟨y,yj,xy⟩ := lift _ xi
  refine ⟨⟨y,yj,rfl⟩,?_⟩
  intro t tj
  have td := o.1 _ jD _ tj
  by_cases tk : t ∈ k
  · have yn := (mem_sdiff.mp ((ls.range y).mpr ⟨_,o.1 _ hi _ xi,xy⟩)).2
    refine ⟨y,yj,?_⟩
    rcases o.2.2 _ (o.1 _ jD _ yj) _ hk with lt|eq|gt
    · exact (yn lt).elim
    · exact eq.symm ▸ tk
    exact o.2.1 _ (o.1 _ jD _ yj) _ gt _ tk
  obtain ⟨u,ud,ut⟩ := (ls.range t).mp (mem_sdiff.mpr ⟨td,tk⟩)
  have ui := (ls.strict _ ud _ hi _ td _ jD ut ij).mpr tj
  obtain ⟨w,wi,uw⟩ := lim.2 _ ui
  obtain ⟨z,zj,wz⟩ := lift _ wi
  exact ⟨z,zj,(ls.strict _ ud _ (o.1 _ hi _ wi) _ td _ (o.1 _ jD _ zj) ut wz).mp uw⟩

theorem widen (W : Space M) (hyp : Hyp M D L) (hv : V ∈ M) (s : Scale M D L V)
    (bl : b ∈ L) :
    ∃ R ∈ M, Scale M D L R ∧ Wide b L R ∧ (Wide b L V → R = V) := by
  by_cases wide : Wide b L V
  · exact ⟨V,hv,s,wide,fun _ => rfl⟩
  have hd := hyp.index
  have o := hyp.cf.1
  have ol := hyp.singular.1.1.1
  obtain ⟨k,hk,r,hr,kr,br⟩ := s.1.2.2 _ bl
  have sub : D \ k ⊆ D := fun _ h => (mem_sdiff.mp h).1
  obtain ⟨a,am,incl,oa,F,fm,ls⟩ := listing W hd o (diff_mem W hd (W.down hd hk)) sub
  let R := pairSep (fun i t => ∃ j ∈ D, pair i j ∈ F ∧ pair j t ∈ V) a L
  have v := (two hv fm).cons hd
  have rm : R ∈ M := relation W am hyp.bound v _ (Test.someIn W (parameter v 0).up.up
    ((Test.edge W Slot.new.up.up Slot.new (parameter v 2).up.up.up).and
      (Test.edge W Slot.new Slot.new.up (parameter v 1).up.up.up)))
  have read (i t) : pair i t ∈ R ↔ i ∈ a ∧ t ∈ L ∧ ∃ j ∈ D, pair i j ∈ F ∧ pair j t ∈ V :=
    rel_pair
  have mono {i j x y} (_id : i ∈ D) (jd : j ∈ D) (lt : i ∈ j)
      (xl : x ∈ L) (yl : y ∈ L) (ix : pair i x ∈ V) (jy : pair j y ∈ V) : x ∈ y := by
    obtain ⟨t,ty,_,_,nt,_⟩ := (s.2 _ jd _ yl jy).1 _ lt _ xl ix
    exact ol.2.1 _ yl _ ty _ nt.1
  have row : RegularRow M a L R := by
    refine ⟨⟨rel_sub,?_⟩,?_,?_⟩
    · intro i ia
      obtain ⟨j,ij,one⟩ := ls.inject.1.2 i ia
      have jd := (pair_mem_prod.mp (ls.inject.1.1 ij)).2
      obtain ⟨t,jt,un⟩ := s.1.1.2 _ jd
      refine ⟨t,(read _ _).mpr ⟨ia,(pair_mem_prod.mp (s.1.1.1 jt)).2,j,jd,ij,jt⟩,?_⟩
      intro y iy
      obtain ⟨_,_,z,_,iz,zy⟩ := (read _ _).mp iy
      exact un _ (one _ iz ▸ zy)
    · intro i _ t tl it
      obtain ⟨_,_,j,jd,_,jt⟩ := (read _ _).mp it
      obtain ⟨dt,reg⟩ := s.1.2.1 j jd _ tl jt
      refine ⟨?_,reg⟩
      rcases eq_or_ne a D with rfl|ne
      · exact dt
      exact ol.2.1 _ tl _ dt _ (ord_cut oa o incl ne)
    · intro y yl
      obtain ⟨j,jd,t,tl,jt,yt⟩ := s.1.2.2 _ yl
      by_cases jk : j ∈ k
      · obtain ⟨i,ia,ik⟩ := (ls.range _).mp (mem_sdiff.mpr ⟨hk,mem_irrefl _⟩)
        exact ⟨i,ia,r,hr,(read _ _).mpr ⟨ia,hr,k,hk,ik,kr⟩,
          ol.2.1 _ hr _ (mono jd hk jk tl hr jt kr) _ yt⟩
      obtain ⟨i,ia,ij⟩ := (ls.range _).mp (mem_sdiff.mpr ⟨jd,jk⟩)
      exact ⟨i,ia,t,tl,(read _ _).mpr ⟨ia,tl,j,jd,ij,jt⟩,yt⟩
  have eq : a = D := by
    by_contra ne
    apply hyp.cf.2.2 _ (ord_cut oa o incl ne)
    refine ⟨R,rm,row.1,?_⟩
    intro t tl
    obtain ⟨i,hi,x,xl,ix,tx⟩ := row.2.2 _ tl
    exact ⟨i,hi,x,xl,ix,.inr tx⟩
  subst a
  refine ⟨R,rm,⟨row,?_⟩,?_,fun h => (wide h).elim⟩
  · intro i id y yl iy
    obtain ⟨_,_,j,jd,ij,jy⟩ := (read _ _).mp iy
    obtain ⟨before,after⟩ := s.2 _ jd _ yl jy
    constructor
    · intro w wi t tl wt
      obtain ⟨wd,_,z,zd,wz,zt⟩ := (read _ _).mp wt
      exact before z ((ls.strict _ wd _ id _ zd _ jd wz ij).mp wi) t tl zt
    intro lim
    obtain ⟨u,uy,v,vy,init,nx,upper⟩ := after (limit_positions o hk ls id jd ij lim)
    refine ⟨u,uy,v,vy,init,nx,?_⟩
    intro w wi t tl wt
    obtain ⟨wd,_,z,zd,wz,zt⟩ := (read _ _).mp wt
    exact upper z ((ls.strict _ wd _ id _ zd _ jd wz ij).mp wi) t tl zt
  · have zd : ord 0 ∈ D := by
      have d := rank_code o
      have m : k ∈ ord D.rank := d.symm ▸ hk
      obtain ⟨x,hx,_⟩ := element m
      exact d ▸ order_code.mpr (bot_le.trans_lt hx)
    obtain ⟨u,zu,_⟩ := row.1.2 _ zd
    obtain ⟨_,ul,j,jd,zj,ju⟩ := (read _ _).mp zu
    refine ⟨u,ul,zu,?_⟩
    rcases o.2.2 _ jd _ hk with lt|eq|gt
    · exact ((mem_sdiff.mp ((ls.range _).mpr ⟨_,zd,zj⟩)).2 lt).elim
    · subst j
      exact (s.1.1.2 _ hk).unique kr ju ▸ br
    exact ol.2.1 _ ul _ (mono hk jd gt hr ul kr ju) _ br

end ClosedSites.Shared
end
