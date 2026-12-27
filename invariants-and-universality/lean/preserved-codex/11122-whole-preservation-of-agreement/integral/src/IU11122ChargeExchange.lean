import IU11122RectangleDistributive

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

theorem paired_estimate {i j k l x y z u v w : N V}
    (xz : z ≤ x+y+2) (ix : x ≤ i+j+2) (ky : y ≤ k+l+2)
    (uv : u+v ≤ w+1) (ik : i+k ≤ u+1) (jl : j+l ≤ v+1) :
    z ≤ w+(1+1+1+2+2+2) := by
  calc
    _ ≤ i+j+2+(k+l+2)+2 := xz.trans (add_le_add_left (add_le_add ix ky) _)
    _ = (i+k+(j+l))+(2+2+2) := by ring
    _ ≤ (u+1+(v+1))+(2+2+2) := add_le_add_left (add_le_add ik jl) _
    _ = (u+v)+(1+1+2+2+2) := by ring
    _ ≤ (w+1)+(1+1+2+2+2) := add_le_add_left uv _
    _ = _ := by ring

theorem charge_exchange (ci : Cut V.toSets i) (cj : Cut V.toSets j)
    (ck : Cut V.toSets k) (cl : Cut V.toSets l) (cx : Cut V.toSets x)
    (cy : Cut V.toSets y) (cz : Cut V.toSets z) (cu : Cut V.toSets u) (cv : Cut V.toSets v)
    (ix : Add V.toSets i j x) (ky : Add V.toSets k l y)
    (xz : Add V.toSets x y z) (ik : Add V.toSets i k u) (jl : Add V.toSets j l v) :
    Add V.toSets u v z := by
  obtain ⟨w,cw,uw⟩ := add_exists cu cv
  have eq : z=w := by
    apply small_eq cz cw (1+1+1+2+2+2) (1+1+1+2+2+2)
    intro m hm
    have a := sum_grid ci cj cx ix hm
    have b := sum_grid ck cl cy ky hm
    have c := sum_grid cx cy cz xz hm
    have d := sum_grid ci ck cu ik hm
    have e := sum_grid cj cl cv jl hm
    have f := sum_grid cu cv cw uw hm
    exact ⟨paired_estimate c.2 a.2 b.2 f.1 d.1 e.1,paired_estimate f.2 d.2 e.2 c.1 a.1 b.1⟩
  rwa [eq]

theorem zero_add_charge (a : Add V.toSets V.empty x z) : x=z := by
  rcases a with ⟨_,e⟩|⟨e,h⟩|⟨ne,_⟩
  · exact e
  · exact e.trans h
  exact (ne rfl).elim

theorem rect_inclusion (a : RectProduct V x y u) (b : RectProduct V z w v)
    (l : V.sub x z) (r : V.sub y w) : V.sub u v := by
  intro i m
  obtain ⟨pi,p,q,t,h,k,s,lt⟩ := (a i).mp m
  exact (b _).mpr ⟨pi,p,q,t,l _ h,r _ k,s,lt⟩

end
end IU11122
