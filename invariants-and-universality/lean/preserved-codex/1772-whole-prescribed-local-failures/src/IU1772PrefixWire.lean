import IU1772PrefixGate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def wire (M X C R i : ZFSet.{u}) :=
  pairSep (fun a p => split M p fun b _ => pair (pair i C) (pair a b) ∈ R) X C

theorem wire_iff (ha : a ∈ X) (hp : pair b f ∈ C) (bm : b ∈ M) (fm : f ∈ M) :
    pair a (pair b f) ∈ wire M X C R i ↔ pair (pair i C) (pair a b) ∈ R :=
  rel_pair.trans ((and_iff_right ha).trans ((and_iff_right hp).trans
    (split_iff.trans ((and_iff_right bm).trans (and_iff_right fm)))))

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W

def wireBitTest (hi : Slot ctx i) (hc : Slot ctx c) (ha : Slot ctx a)
    (hp : Slot ctx p) (hr : Slot ctx r) :
    Test ctx (fun v => pair (pair (i v) (c v)) (pair (a v) (p v)) ∈ r v) := by
  apply ((Test.pairIs W ha.up hp.up Slot.new).and
    (doubleEdge W hi.up hc.up Slot.new hr.up)).ex.iff_of
  intro v m
  exact ⟨fun ⟨w,_,e,k⟩ => by dsimp only at e k; subst w; exact k,
    fun k => ⟨_,W.pairing (ha.inside m) (hp.inside m),rfl,k⟩⟩

def wireTest (hx : Slot ctx x) (hc : Slot ctx c) (hr : Slot ctx r)
    (hi : Slot ctx i) (hy : Slot ctx y) :
    Test ctx (fun v => y v = wire M (x v) (c v) (r v) (i v)) :=
  relationTest W hx hc hy
    (fun v a p => split M p fun b _ => pair (pair (i v) (c v)) (pair a b) ∈ r v)
    (splitTest W (ctx := ctx.more.more) Slot.new
      (fun z b _ => pair (pair (i z.2.2) (c z.2.2)) (pair z.2.1 b) ∈ r z.2.2)
      (wireBitTest W hi.up.up.up.up hc.up.up.up.up Slot.new.up.up.up Slot.new.up hr.up.up.up.up))
end

theorem wire_mem (W : Space M) (xm : X ∈ M) (cm : C ∈ M) (rm : R ∈ M)
    (im : i ∈ M) : wire M X C R i ∈ M := by
  have v := (two im cm).cons rm
  exact relation W xm cm v _ (splitTest W (ctx := (root M (push R (push i (fun _ => C)))).more.more)
    Slot.new (fun z b _ => pair (pair i C) (pair z.2.1 b) ∈ R)
    (wireBitTest W (parameter v 1).up.up.up.up (parameter v 2).up.up.up.up
      Slot.new.up.up.up Slot.new.up (parameter v 0).up.up.up.up))

def Action (M D t i C O R K H Y : ZFSet.{u}) :=
  ∃ U ∈ M, U = wire M (prod t t) C R i ∧
  ∃ F ∈ M, F = guest M t C K ∧
  ∃ Z ∈ M, Z = pull M (prod t t) C H ∧ Y = gate M D C O U F Z t i

def action (M D t i C O R K H : ZFSet.{u}) :=
  gate M D C O (wire M (prod t t) C R i) (guest M t C K) (pull M (prod t t) C H) t i

theorem action_iff (W : Space M) (tm : t ∈ M) (im : i ∈ M) (cm : C ∈ M)
    (rm : R ∈ M) (km : K ∈ M) (hm : H ∈ M) :
    Action M D t i C O R K H Y ↔ Y = action M D t i C O R K H := by
  constructor
  · rintro ⟨_,_,rfl,_,_,rfl,_,_,rfl,h⟩
    exact h
  · exact fun h => ⟨_,wire_mem W (W.prod tm tm) cm rm im,rfl,
      _,guest_mem W tm cm km,rfl,_,pull_mem W (W.prod tm tm) cm hm,rfl,h⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
end
