import IU1772ObservationsWindows
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def footprint (t J v d : ZFSet.{u}) := v ∪ collect t d J

variable {a₁ a₂ : El t → ZFSet.{u}}

theorem footprint_matrix (W : Space N) (tm : t ∈ N) (em : e ∈ N) (jm : J ∈ N)
    (ev : Encoded N a₁) (ed : Encoded N a₂) (vs : ∀ j, a₁ j ⊆ t) (ds : ∀ j, a₂ j ⊆ e) :
    ∃ R ∈ N, Matrix t R (fun j => footprint t J (a₁ j) (a₂ j)) := by
  obtain ⟨A,am,p⟩ := Encoded.rows W tm tm ev vs
  obtain ⟨B,bm,q⟩ := Encoded.rows W tm em ed ds
  have l : Matrix t A a₁ := p
  have r : Matrix e B a₂ := q
  let R := pairSep (fun i y => pair i y ∈ A ∨ ∃ x ∈ e, pair i x ∈ B ∧ pair x y ∈ J) t t
  have v := ((two am bm).cons jm).cons em
  have rm : R ∈ N := relation W tm tm v _
    ((Test.edge W Slot.new.up Slot.new (parameter v 2).up.up).or
      (Test.someIn W (parameter v 0).up.up
        ((Test.edge W Slot.new.up.up Slot.new (parameter v 3).up.up.up).and
          (Test.edge W Slot.new Slot.new.up (parameter v 1).up.up.up))))
  refine ⟨R,rm,?_⟩
  intro i
  apply ZFSet.ext
  intro y
  dsimp only
  rw [payload_iff,rel_pair,footprint,mem_union,collect_iff]
  constructor
  · rintro ⟨yt,_,_,h|⟨x,xe,g,u⟩⟩
    · exact .inl ((l.read i yt).mpr h)
    exact .inr ⟨yt,x,(r.read i xe).mpr g,u⟩
  rintro (h|⟨yt,x,m,u⟩)
  · have yt := vs i h
    exact ⟨yt,i.property,yt,.inl ((l.read i yt).mp h)⟩
  exact ⟨yt,i.property,yt,.inr ⟨_,ds i m,(r.read i (ds i m)).mp m,u⟩⟩

theorem reflect_keys (W : Space N) (c : Arithmetic N n t)
    (q : Matrix t R a₁) (vs : ∀ j, a₁ j ⊆ t) (m : ∀ j, a₁ j ∈ N)
    (u : ∀ j, SmallIn N n (a₁ j)) :
    Thin.Bounded t R ∧ ∀ z : El t, (∃ x, x ∈ z.val) → Cof N z.val n → Reflects t R z.val →
    ∃ y ∈ z.val, ∀ k ∈ z.val, y ∈ k → ∀ i : El t, i.val ∈ z.val →
      ∀ x ∈ a₁ i, x ∈ a₁ z → x ∈ k := by
  obtain ⟨D,d,_⟩ := c.room
  have it := high_index W c.tm c.rt c.nt d
  have o := c.rt.1.1
  constructor
  · intro i l
    let j : El t := ⟨i,l⟩
    obtain ⟨x,xn,b⟩ := u j
    obtain ⟨k,kt,r⟩ := small_bound W it c.rt (m j) (vs j) ⟨_,o.1 _ c.nt _ xn,b⟩
    exact ⟨k,kt,fun _ h g => r ((q.read j h).mpr g)⟩
  intro z ne cf cl
  have iz := indexed_part W it o z.property
  let I := pairSep (fun x y => x = y) (a₁ z) z.val
  have im : I ∈ N := relation W (m z) iz.1 (two (m z) iz.1) _ (Test.eq Slot.new.up Slot.new)
  obtain ⟨y,yz,r⟩ := press W c.idx.1 iz (o.sub z.property) cf ne (m z) (u z) im
    (fun _ _ _ _ _ _ p q => (rel_pair.mp p).2.2.symm.trans (rel_pair.mp q).2.2)
  refine ⟨y,yz,?_⟩
  intro k kz yk i li x xi xz
  have xz' := cl _ li _ (vs i xi) ((q.read i (vs i xi)).mp xi)
  exact (o.sub z.property).2.1 _ kz _ yk _ (r _ xz _ xz' (rel_pair.mpr ⟨xz,xz',rfl⟩))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
end
