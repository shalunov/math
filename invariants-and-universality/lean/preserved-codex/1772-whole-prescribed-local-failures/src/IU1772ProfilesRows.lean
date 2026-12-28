import IU1772ProfilesCut
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Profiles
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {v₁ v₂ : El e → ZFSet.{u}}

theorem compare_rows (W : Space M) (h : Hyp M D L) (c : Capacity M n t e)
    (dt : D ∈ t) (jd : i ∈ D)
    (u : Fits M t U) (fm : F ∈ M) (v : Matrix (prod e U) F v₁)
    (sm : ∀ i, SmallIn M t (v₁ i)) :
    Compare M t e (comparisons M e U F) := by
  have o := c.upper.rt.1.1
  have em := c.upper.tm
  have tm := c.lower.tm
  refine ⟨comparisons_mem W em u.1 fm,?_⟩
  intro k ke
  have l : Fits M t k := ⟨W.down em ke,c.upper.bound _ ke⟩
  have p := l.prod W tm c.upper.sq u
  have z : Fits M t (Short M t (prod k U)) := ⟨short_mem W tm p.1,
    short_count W h c.upper.idx c.upper.reg dt jd p.1 p.2⟩
  have sub : prod k U ⊆ prod e U := by
    intro a m
    obtain ⟨x,b,y,l,rfl⟩ := mem_prod.mp m
    exact pair_mem_prod.mpr ⟨o.1 _ ke _ b,l⟩
  have g := restricted W em tm p.1 fm v sub sm
  refine ⟨_,z,_,g,?_,?_⟩
  · intro i
    have m := Encoded.mem W g i
    exact short_iff.mpr ⟨fun _ r => (mem_inter.mp r).2,m,
      small_sub W tm (sm i) m (fun _ r => (mem_inter.mp r).1)⟩
  intro i j
  rw [comparisons_iff W em ke i j]
  constructor
  · intro a
    apply ZFSet.ext
    intro x
    rw [mem_inter,mem_inter]
    apply and_congr_left
    intro m
    obtain ⟨p,l,y,q,rfl⟩ := mem_prod.mp m
    exact (v.read i (sub m)).trans ((a _ l _ q).trans (v.read j (sub m)).symm)
  intro eq x xk y yu
  have xy := pair_mem_prod.mpr ⟨xk,yu⟩
  have m := sub xy
  rw [← v.read i m,← v.read j m,← @and_iff_left _ (pair x y ∈ v₁ i) xy,← mem_inter,eq,mem_inter,and_iff_left xy]

def AgreeRows {e : ZFSet.{u}} (U : ZFSet.{u}) (a f : El e → ZFSet.{u})
    (i j : El e) := ∀ x ∈ a i, x ∈ a j → ∀ y ∈ U, pair x y ∈ f i ↔ pair x y ∈ f j

theorem row_scheme (W : Space M) (h : Hyp M D L) (c : Capacity M n t e)
    (dt : D ∈ t) (jd : i ∈ D)
    (u : Fits M t U) (r : Encoded M v₁) (s : Encoded M v₂)
    (b : ∀ i, v₁ i ⊆ e) (d : ∀ i, v₂ i ⊆ prod e U)
    (sr : ∀ i, SmallIn M t (v₁ i)) (ss : ∀ i, SmallIn M t (v₂ i)) :
    Scheme M t e (AgreeRows U v₁ v₂) := by
  have em := c.upper.tm
  have tm := c.lower.tm
  have o := c.upper.rt.1.1
  obtain ⟨R,m,a⟩ := Encoded.rows W em em r b
  obtain ⟨F,fm,g⟩ := Encoded.rows W em (W.prod em u.1) s d
  have q : Matrix e R v₁ := a
  have v : Matrix (prod e U) F v₂ := g
  refine ⟨_,_,compare_rows W h c dt jd u fm v ss,m,?_,?_⟩
  · intro i ie
    let j : El e := ⟨i,ie⟩
    obtain ⟨k,ke,t⟩ := small_bound W (c.index W) c.upper.rt (Encoded.mem W r j) (b j)
      (show SmallIn M e (v₁ j) from by
        obtain ⟨x,xt,p⟩ := sr j
        exact ⟨_,o.1 _ c.upper.nt _ xt,p⟩)
    exact ⟨k,ke,fun _ y h => t ((q.read j y).mpr h)⟩
  intro z _ nz cf cl
  have zm := W.down em z.property
  have iz := indexed_part W (c.index W) o z.property
  have lm := Encoded.mem W r z
  let I := pairSep (fun x y => x = y) (v₁ z) z.val
  have im : I ∈ M := relation W lm zm (two lm zm) _ (Test.eq Slot.new.up Slot.new)
  obtain ⟨k,kz,l⟩ := press W tm iz (o.sub z.property) cf nz lm (sr z) im
    (fun _ _ _ _ _ _ p q => (rel_pair.mp p).2.2.symm.trans (rel_pair.mp q).2.2)
  refine ⟨k,kz,?_⟩
  intro j jz kj i iz a x p r' y yU
  have xe := b i p
  have xz := cl _ iz _ xe ((q.read i xe).mp p)
  have xk := l _ r' _ xz (rel_pair.mpr ⟨r',xz,rfl⟩)
  have xj := (o.sub z.property).2.1 _ jz _ kj
  have same := (comparisons_iff W em (o.1 _ z.property _ jz) z i).mp a
  have xy := pair_mem_prod.mpr ⟨xe,yU⟩
  exact (v.read i xy).trans ((same _ (xj _ xk) _ yU).symm.trans (v.read z xy).symm)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Profiles
end
