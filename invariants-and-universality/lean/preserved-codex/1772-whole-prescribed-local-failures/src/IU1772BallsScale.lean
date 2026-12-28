import IU1772BallsLost
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Balls
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def BadCofinal (N r : ZFSet.{u}) :=
  ∀ a ∈ r, ∃ b ∈ r, a ∈ b ∧ Infinite N b ∧ ¬∃ H ∈ N, Universal N b H

theorem accumulating (d : LimitBase N r O) (sc : Scale N D L V)
    (tab : Table N D L V S T E J)
    (localLaw : ∀ b ∈ N, Infinite N b → ((∃ H ∈ N, Universal N b H) ↔ b ∉ J))
    (co : CofSelected J r) : BadCofinal N r := by
  intro a ar
  obtain ⟨m,mr,am,om⟩ := bounded_pair d ar (o_lt d)
  obtain ⟨b,br,bj,mb⟩ := co _ mr
  obtain ⟨i,hi,_,t⟩ := (tab.selected.2 _).mp bj
  obtain ⟨v,q,_⟩ := sc.1.1.2 _ hi
  have vl := (pair_mem_prod.mp (sc.1.1.1 q)).2
  have bl := (pair_mem_prod.mp (tab.tau.2.1.1 t)).2
  have j := (tab.tau.2.2 _ hi _ vl q _ bl).mp t
  have ab := d.sing.1.1.1.2.1 _ br _ mb _ am
  have ob := d.sing.1.1.1.2.1 _ br _ mb _ om
  have inf := (omega d.space d.om d.digits).1
  have ib : Infinite N b := ⟨j.2.1,fun l => inf.2 ⟨inf.1.1,l.2.2 _ ob,fun _ k =>
    l.2.2 _ (j.2.1.1.1 _ ob _ k)⟩⟩
  exact ⟨_,br,ab,ib,fun h => (localLaw _ (d.space.down d.rm br) ib).mp h bj⟩

def Bad (N b : ZFSet.{u}) :=
  Infinite N b ∧ ¬∃ H ∈ N, Universal N b H

variable {α : Type (u+1)} {ctx : Env N α} {b' : α → ZFSet.{u}}

def badTest (W : Space N) (b : Slot ctx b') : Test ctx (fun i => Bad N (b' i)) :=
  (Test.and (Test.Infinite W b) (Test.not (Test.ex (Test.and (Test.Simple W b.up Slot.new) (Test.all (Test.imp (Test.Simple W b.up.up Slot.new) (Test.ex (Test.Induced W b.up.up.up Slot.new.up b.up.up.up Slot.new.up.up Slot.new))))))))

structure Levels (N r O C F : ZFSet.{u}) : Prop extends LimitBase N r O where
  sq : Squares N r
  cr : C ∈ r
  fm : F ∈ N
  fn : IsFunc C r F
  size : ∀ c b, pair c b ∈ F → C ∈ b ∧ Bad N b
  high : ∀ a ∈ r, ∃ c ∈ C, ∃ b ∈ r, pair c b ∈ F ∧ a ∈ b

theorem levels (d : LimitBase N r O) (sq : Squares N r) (bc : BadCofinal N r) :
    ∃ C F, Levels N r O C F := by
  have W := d.space
  have o := d.sing.1.1.1
  obtain ⟨C,cr,_,⟨g,gm,co⟩,_⟩ := d.sing.2
  have cm := W.down d.rm cr
  let Q (c b : ZFSet.{u}) := C ∈ b ∧ Bad N b ∧ ∃ a ∈ r, pair c a ∈ g ∧ a ∈ b
  have v := (two cm gm).cons d.rm
  have m : pairSep Q C r ∈ N := relation W cm d.rm v _
    (Test.and (Test.mem (parameter v 1).up.up Slot.new) (Test.and (badTest W Slot.new) (Test.someIn W (parameter v 0).up.up (Test.and (Test.edge W Slot.new.up.up Slot.new (parameter v 2).up.up.up) (Test.mem Slot.new Slot.new.up)))))
  have all (c) (hc : c ∈ C) : ∃ b ∈ r, Q c b := by
    obtain ⟨a,e,_⟩ := co.1.2 _ hc
    have ar := (pair_mem_prod.mp (co.1.1 e)).2
    obtain ⟨v,vr,av,cv⟩ := bounded_pair d ar cr
    obtain ⟨b,br,vb,h⟩ := bc v vr
    exact ⟨_,br,o.2.1 _ br _ vb _ cv,h,_,ar,e,o.2.1 _ br _ vb _ av⟩
  obtain ⟨F,fm,fn,z⟩ := internal_choice W d.ac cm d.rm m all
  refine ⟨C,F,d,sq,cr,fm,fn,fun _ _ e => ⟨(z _ _ e).1,(z _ _ e).2.1⟩,?_⟩
  intro x xr
  obtain ⟨c,hc,a,_,k,v⟩ := co.2 _ xr
  obtain ⟨b,e,_⟩ := fn.2 _ hc
  have br := (pair_mem_prod.mp (fn.1 e)).2
  obtain ⟨_,_,w,_,p,wb⟩ := z _ _ e
  have ab := (co.1.2 _ hc).unique p k ▸ wb
  exact ⟨_,hc,_,br,e,v.elim (fun h => h.symm ▸ ab) (fun l => o.2.1 _ br _ ab _ l)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Balls
end
