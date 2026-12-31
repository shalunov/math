import Directed.Tapes
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

/- Tests on record space use the single binary code of the
seven coordinates. The law draws an independent positive-weight
index pair and an independent fresh input to the chart. -/
namespace Design
variable (d : Design M)

def seed (B R S₀ : Real M) : Seed M :=
  ⟨B,Program.readout R d.bits,Program.readout S₀ d.bits⟩

def outputs (B R : Real M) (i j : N M) (S₀ : Real M) : Report M :=
  { d.report (d.seed B R S₀) i j with root := R }

def draw (B R : Real M) (A₀ : Real M) :=
  let n := index (fstTape A₀)
  (d.outputs B R (lo n) (hi n) (sndTape A₀)).pack

theorem draw_join (B R A₀ S₀ : Real M) :
    d.draw B R (join A₀ S₀) = (d.outputs B R (lo (index A₀)) (hi (index A₀)) S₀).pack := by
  simp only [draw,fst_join,snd_join]

theorem draw_base (B R A₀ : Real M) : fstTape (d.draw B R A₀) = B :=
  fst_join _ _

theorem draw_root (B R A₀ : Real M) : fstTape (sndTape (d.draw B R A₀)) = R := by
  unfold draw
  simp only [Report.pack,snd_join,fst_join]
  rfl

theorem outputsD (a : RV A x) (b : RV A y) (u : Num A p) (v : Num A q)
    (s : RV A z) : RV A (fun w => (d.outputs (x w) (y w) (p w) (q w) (z w)).pack) := by
  let r := Program.readoutD b (Num.const d.bits)
  let c := Program.readoutD s (Num.const d.bits)
  let t := Program.readoutD (a.join (r.join c)) (Num.const d.main)
  exact a.join (b.join (c.join ((tokenD (u.cp v)).join
    ((a.join (permD r c u)).join (a.join (permD r t v))))))

theorem drawD (a : RV A x) (b : RV A y) (w : RV A z) :
    RV A (fun v => d.draw (x v) (y v) (z v)) :=
  let n := indexD (fstD w)
  d.outputsD a b n.lo n.hi (sndD w)

def eta (B R : Real M) (E : Real M → Prop) :=
  AE (fun x => E (d.draw B R x))

/-- Almost sure statements for the full fixed-name, fixed-root
experiment are exactly the statements holding for every pair of
indices on a conull set of chart tapes. -/
theorem eta_iff {E : Real M → Prop} (ad : AD M) (e : Region M E) :
    d.eta B R E ↔ ∀ i j, AE (fun x => E (d.outputs B R i j x).pack) := by
  have r : Region M (fun x => E (d.draw B R x)) :=
    fun x => e (d.drawD (RV.const B) (RV.const R) x)
  unfold eta
  rw [fubini false ad r]
  constructor
  · intro a i j
    obtain ⟨w,h,t⟩ := index_hit a (cp i j)
    exact t.mono fun s g => by
      change E (d.draw B R (join w s)) at g
      simpa only [draw_join,h,lo_cp,hi_cp] using g
  intro v
  apply certain
  intro w
  apply (v (lo (index w)) (hi (index w))).mono
  intro s g
  change E (d.draw B R (join w s))
  rw [draw_join]
  exact g

/-- On its exact event the actual sampled tuple is recovered by the
same decoder. In particular the sampled index fields are unchanged. -/
theorem outputs_decode (h : High J P C)
    (r : d.root (d.seed B R T) = R)
    (v : d.Original J P C (d.seed B R T) i j) :
    let a := d.outputs B R i j T
    d.decode J P C a.left a.right = some a := by
  let s := d.seed B R T
  have g : d.outputs B R i j T = d.report s i j := by
    change { d.report s i j with root := R } = d.report s i j
    exact congrArg (fun t => { d.report s i j with root := t }) r.symm
  simp only [g]
  exact v.read h

end Design
end Directed
