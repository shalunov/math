import IU1772CutSitesBound
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def CoversAt (C O R F x y c : ZFSet.{u}) :=
  ∀ a ∈ C, Live F a → ∃ b ∈ C, Live F b ∧ Verdict C O R x y b ∧ Under b c ∧
    ∃ w ∈ C, Live F w ∧ pair w a ∈ O ∧ pair w b ∈ O

section
variable {α : Type (u+1)} {ctx : Env U α}
    {v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : α → ZFSet.{u}} (tr : Transitive U)
include tr
def coversTest (c : Slot ctx v₁) (o : Slot ctx v₂) (r : Slot ctx v₃) (f : Slot ctx v₄)
    (x : Slot ctx v₅) (y : Slot ctx v₆) (k : Slot ctx v₇) :
    Test ctx (fun w => CoversAt (v₁ w) (v₂ w) (v₃ w) (v₄ w) (v₅ w) (v₆ w) (v₇ w)) :=
  allAt tr c ((liveTest tr f.up Slot.new).imp (someAt tr c.up
    ((liveTest tr f.up.up Slot.new).and
      ((verdictTest tr c.up.up o.up.up r.up.up x.up.up y.up.up Slot.new).and
        ((underTest tr Slot.new k.up.up).and (someAt tr c.up.up
          ((liveTest tr f.up.up.up Slot.new).and
            ((linked tr Slot.new Slot.new.up.up o.up.up.up).and
              (linked tr Slot.new Slot.new.up o.up.up.up)))))))))
end

theorem reflect_test (l : ElementaryIn Y U) {v : Nat → ZFSet.{u}} (p : Params Y v)
    {d : ZFSet.{u} → Prop} (df : Test (root U v) d) (ex : ∃ a ∈ U, d a) :
    ∃ a ∈ Y, d a := by
  obtain ⟨φ,h⟩ := df
  obtain ⟨b,m,k⟩ := ex
  have x : Holds U v (.ex φ) := ⟨b,m,(h b m).mpr k⟩
  obtain ⟨a,u,b'⟩ := (l.2 _ _ p).mpr x
  exact ⟨a,u,(h a (l.1 u)).mp ((l.2 _ _ (p.cons u)).mp b')⟩

theorem reflect_bound (tr : Transitive U) (l : ElementaryIn Y U) (q : Face t Y z)
    (tm : t ∈ Y) (cm : C ∈ Y) (om : O ∈ Y) (rm : R ∈ Y) (fm : F ∈ Y)
    (xz : x ∈ z) (yz : y ∈ z) (ot : OrdinalSet t) (zt : z ∈ t)
    (ex : ∃ c ∈ t, CoversAt C O R F x y c) :
    ∃ c ∈ z, CoversAt C O R F x y c := by
  have xx := (q _ (ot.1 _ zt _ xz)).mp xz
  have yy := (q _ (ot.1 _ zt _ yz)).mp yz
  have v := (((((two cm om).cons rm).cons fm).cons xx).cons yy).cons tm
  have v' : Params U _ := fun i => l.1 (v i)
  have d := (Test.mem input (parameter v' 0)).and
    (coversTest tr (parameter v' 5) (parameter v' 6) (parameter v' 4) (parameter v' 3)
      (parameter v' 2) (parameter v' 1) input)
  obtain ⟨c,k,w⟩ := ex
  obtain ⟨a,b,m,h⟩ := reflect_test l v d ⟨c,tr _ (l.1 tm) k,k,w⟩
  exact ⟨a,(q _ m).mpr b,h⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
end
