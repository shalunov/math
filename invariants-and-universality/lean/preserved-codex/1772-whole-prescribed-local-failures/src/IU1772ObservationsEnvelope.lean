import IU1772ObservationsLens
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
theorem envelope (W : Space N) (tm : t ∈ N) (ie : Indexed N e)
    (reg : Regular N e) (te : t ∈ e) {v : El t → ZFSet.{u}}
    (enc : Encoded N v) (sub : ∀ j, v j ⊆ e)
    (sm : ∀ j, SmallIn N e (v j)) : ∃ b ∈ e, ∀ j, v j ⊆ b := by
  obtain ⟨F,fm,r⟩ := Encoded.rows W tm ie.1 enc sub
  have q : Matrix e F v := r
  have pars := two ie.1 fm
  let R := pairSep (Bounds e F) t e
  have rm : R ∈ N := relation W tm ie.1 pars _
    (Thin.boundTest W (parameter pars 0).up.up (parameter pars 1).up.up Slot.new.up Slot.new)
  have ex (i) (it : i ∈ t) : ∃ y ∈ e, pair i y ∈ R := by
    let j : El t := ⟨i,it⟩
    obtain ⟨y,m,s⟩ := small_bound W ie reg (Encoded.mem W enc j) (sub j) (sm j)
    exact ⟨_,m,rel_pair.mpr ⟨it,m,fun _ h k => s ((q.read j h).mpr k)⟩⟩
  obtain ⟨g,gm,gn,h⟩ := selected_fn W tm ie rm ex
  obtain ⟨b,be,l⟩ := bounded_func reg te gm gn
  refine ⟨_,be,?_⟩
  intro j x k
  obtain ⟨y,m,_⟩ := gn.2 _ j.property
  exact reg.1.1.2.1 _ be _ (l _ j.property _ m) _
    ((rel_pair.mp (h _ _ m)).2.2 _ (sub j k) ((q.read j (sub j k)).mp k))

def span (b J k : ZFSet.{u}) := ZFSet.sep (fun j => ∃ y ∈ k, pair j y ∈ J) b

theorem span_mem (W : Space M) (bm : b ∈ M) (jm : J ∈ M) (km : k ∈ M) :
    span b J k ∈ M :=
  let q := two jm km
  sep_mem W bm q _ (Test.someIn W (parameter q 1)
    (Test.edge W input.up Slot.new (parameter q 0).up))

theorem span_size (W : Space M) (a : Arithmetic M n t)
    (bm : b ∈ M) (jm : J ∈ M) (inj : Injects b t J) (kt : k ∈ t) :
    Fits M n (span b J k) := by
  have km := W.down a.tm kt
  have sm := span_mem W bm jm km
  have ix := indexed_below W a.idx km (a.bound _ kt)
  have p := thin_relation W sm ix jm (fun _ h => (mem_sep.mp h).2) inj.2
  exact ⟨sm,compose_injections W sm km a.idx.1 p (a.bound _ kt)⟩

theorem tagged_size (W : Space M) (a : Arithmetic M n t) (kt : k ∈ t) :
    Fits M n (insert t k) := by
  obtain ⟨D,d,_⟩ := a.room
  have s : Below M {t} n := by
    refine ⟨_,singleton_mem W (W.pairing a.tm (W.down a.idx.1 d)),⟨?_,?_⟩,?_⟩
    · intro z hz
      rw [mem_singleton.mp hz]
      exact pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,d⟩
    · intro x hx
      rw [mem_singleton.mp hx]
      exact ⟨_,mem_singleton.mpr rfl,fun _ l => (pair_inj.mp (mem_singleton.mp l)).2⟩
    · intro x y z hx hy
      exact (pair_inj.mp ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).1
  have eq : insert t k = ({t} : ZFSet.{u}) ∪ k := by
    apply ZFSet.ext
    intro x
    rw [mem_insert_iff,mem_union,mem_singleton]
  rw [eq]
  have km := W.down a.tm kt
  exact ⟨W.union (singleton_mem W a.tm) km,a.sum W (singleton_mem W a.tm) km s (a.bound _ kt)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
end
