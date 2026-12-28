import IU1772WordsProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Decoding
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Joint (C O t H F x z r : ZFSet.{u}) :=
  ∃ p ∈ C, ∃ q ∈ C, ∃ y ∈ t, pair r p ∈ O ∧ pair r q ∈ O ∧
    pair (pair x y) p ∈ H ∧ pair (pair z q) y ∈ F

variable {α : Type (u+1)} {ctx : Env N α}
    {d l m s v f' k' g' a' : α → ZFSet.{u}}

def jointTest (W : Space N) (c : Slot ctx d) (o : Slot ctx l) (t : Slot ctx m)
    (h : Slot ctx s) (f : Slot ctx v) (x : Slot ctx f') (z : Slot ctx k') (r : Slot ctx g') :
    Test ctx (fun a => Joint (d a) (l a) (m a) (s a) (v a) (f' a) (k' a) (g' a)) :=
  Test.someIn W c (Test.someIn W c.up (Test.someIn W t.up.up
    ((Test.edge W r.up.up.up Slot.new.up.up o.up.up.up).and
      ((Test.edge W r.up.up.up Slot.new.up o.up.up.up).and
        ((tripleTest W x.up.up.up Slot.new Slot.new.up.up h.up.up.up).and
          (tripleTest W z.up.up.up Slot.new.up Slot.new f.up.up.up))))))

def miss (C O n t H F x Y : ZFSet.{u}) :=
  ZFSet.sep (fun r => ∃ z ∈ n, z ∉ Y ∧ Joint C O t H F x z r) C

theorem miss_mem (W : Space N) (cm : C ∈ N) (om : O ∈ N) (nm : n ∈ N) (tm : t ∈ N)
    (hm : H ∈ N) (fm : F ∈ N) (xm : x ∈ N) (ym : Y ∈ N) :
    miss C O n t H F x Y ∈ N := by
  let v := ((((((two cm om).cons nm).cons tm).cons hm).cons fm).cons xm).cons ym
  exact sep_mem W cm v _ (Test.someIn W (parameter v 5)
    ((Test.mem Slot.new (parameter v 0).up).not.and
      (jointTest W (parameter v 6).up (parameter v 7).up (parameter v 4).up (parameter v 3).up
        (parameter v 2).up (parameter v 1).up Slot.new input.up)))

variable {P : InternalForcing M} {G : Set P.Conditions}

theorem common (W : Space M) (U : Space N) (sub : M ⊆ N) (ns : NoShort M N n)
    (gen : Generic P G) (sz : SmallIn M n P.carrier)
    (idx : Indexed M n) (on' : OrdinalSet n) (tm : t ∈ M)
    (hm : H ∈ N) (fm : F ∈ N) (xt : x ∈ t) (ym : Y ∈ N)
    (read : ∀ z ∈ n, z ∈ Y ↔ ∃ p ∈ G, ∃ q ∈ G, ∃ y ∈ t,
      pair (pair x y) p.val ∈ H ∧ pair (pair z q.val) y ∈ F) :
    ∃ c ∈ G, ∀ z ∈ n, z ∈ Y ↔
      ∃ r ∈ P.carrier, pair r c.val ∈ P.orderCode ∧ Joint P.carrier P.orderCode t H F x z r := by
  have cm := sub P.carrier_mem
  have nm := sub idx.1
  have m := miss_mem U cm (sub P.order_mem) nm (sub tm) hm fm (sub (W.down tm xt)) ym
  have d : miss P.carrier P.orderCode n t H F x Y ⊆ P.carrier := fun _ h => (mem_sep.mp h).1
  have sm := small_sub U nm (transfer_small sub sz) m d
  have u := (old_small W U sub ns idx on' P.carrier_mem m d sm).1
  obtain ⟨c,hc,k|k⟩ := Thin.meet_or_avoid W gen u
  · obtain ⟨z,hz,e,p,hp,q,hq,y,hy,l,w,a,b⟩ := (mem_sep.mp k).2
    exact (e ((read _ hz).mpr ⟨⟨p,hp⟩,gen.upward hc l,⟨q,hq⟩,gen.upward hc w,y,hy,a,b⟩)).elim
  refine ⟨_,hc,?_⟩
  intro z hz
  constructor
  · intro h
    obtain ⟨p,hp,q,hq,y,hy,a,b⟩ := (read _ hz).mp h
    obtain ⟨u,hu,l,w⟩ := gen.directed hp hq
    obtain ⟨r,_,rc,ru⟩ := gen.directed hc hu
    exact ⟨_,r.property,rc,_,p.property,_,q.property,y,hy,P.trans ru l,P.trans ru w,a,b⟩
  rintro ⟨r,hr,l,v⟩
  by_contra h
  exact k ⟨r,hr⟩ l (mem_sep.mpr ⟨hr,z,hz,h,v⟩)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Decoding
end
