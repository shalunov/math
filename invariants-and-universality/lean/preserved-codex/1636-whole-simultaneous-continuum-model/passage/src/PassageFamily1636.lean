import PassageFormula1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Passage
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}
open FiniteForm (Triple)
open Values (Linear)
variable {D E : GroupCode V} {B : Cube D V.omega} {L : Cube H V.omega}
variable {R : Presentation V D.carrier}
variable {i j k n m r s : V.N}
variable {x y z : Point C.H}
variable {f g : V.N → Point D}
open Cyclic (Basis whole hull_le)
open Summands (Compatible)
open Signs (put read_put kept putD act actD active codes save saved recover)
variable {φ ψ τ : Point C.H → Point D}
variable {Q : Cube D C.H.carrier}
open Signs (turn swap read_swap Alternating)
open Heisenberg (before)
variable {f : V.obj} {W : Signs.Operator C B}
open Signs (Follows)
open Cosets (Restriction)
open Expand (Letters lettersD)
open Stitch (Late)
variable {ρ₀ : Point G → Prop} {p : Restriction ρ₀ H}

theorem local_table (W : Signs.Operator C B) (a : Abelian G) (b : Abelian D)
    (u : V.AtMost G.carrier V.omegaTwo) (d : Internal φ) (h : Linear C n φ)
    (e : Alternating C n.next φ) (s : Cyclic.Group (part G X)) (r : Basis (part G X) I) :
    ∃ t, V.mem t (codes C.H D) ∧ Local W n X φ (act C.H D t) := by
  obtain ⟨H,⟨p⟩⟩ := Cosets.restrict s
  have g : Abelian H := by
    intro x y
    apply p.inj
    rw [p.times,p.times,a]
  obtain ⟨L⟩ := cube g V.omega
  obtain ⟨S⟩ := Signs.operator L B
  obtain ⟨ψ,j,k,m⟩ := Expand.lift S g b (IU16410.ZFCModel.trans (sub_bound p.sub) u)
    (IntegralForms.basis p r) (φ:=fun x => φ (along L C p.val x))
    (fun x => d (alongD L C p.val p.df x)) (pull C L p.toArrow h) (pull_alt C L p.toArrow e)
  have v : Internal (fun x => ψ (along C L (cut H) x)) := fun x => j (alongD C L _ (cutD H) x)
  refine ⟨_,saved (φ:=fun x => ψ (along C L (cut H) x)) v,?_⟩
  rw [recover (φ:=fun x => ψ (along C L (cut H) x)) v]
  exact localize C L p W S h j k m

theorem family (W : Signs.Operator C B) (a : Abelian G) (b : Abelian D)
    (u : V.AtMost G.carrier V.omegaTwo) (d : Internal φ) (h : Linear C n φ)
    (e : Alternating C n.next φ) (s : Cyclic.Sequence G U J) :
    ∃ f, ∀ i : V.N, Local W n (V.ev U i.val) φ (act C.H D (V.ev f i.val)) := by
  obtain ⟨r,t⟩ := V.defineRel V.omega (codes C.H D)
    (fun i j => Local W n (V.ev U i) φ (act C.H D j))
    (localD W d ((DF.const _ U).ev DF.here1) (DF.here _))
  obtain ⟨f,m,v⟩ := select t (fun i l => by
    obtain ⟨g,k⟩ := s.2.2.1 ⟨_,l⟩
    exact local_table W a b u d h e g k)
  exact ⟨_,fun i => by rw [ev_map m i.nat];exact v _ i.nat⟩

theorem eventual (s : Cyclic.Sequence G U J) (n : V.N) (x : Point C.H) :
    Late (V:=V) (fun i => Letters C (V.ev U i.val) n x) := by
  refine N.ind (P:=fun m => Late (V:=V) fun i => Letters C (V.ev U i.val) m x) ?_ ?_ ?_ n
  · apply DP.exN
    apply DP.allN
    apply DP.imp (DP.leN (DN.read DF.here1) (DN.read (DF.here _)))
    exact regionD ((DF.const _ _).ev (DN.read (DF.here _))) (DN.read (DF.input V).up.up)
      (DG.const _ _)
  · apply Late.mono (IntegralForms.covers s (atN C x 0))
    intro i a j h
    rwa [le_antisymm h j.nonneg]
  intro k l
  apply Late.mono (l.both (IntegralForms.covers s (atN C x k.next)))
  intro i t j h
  rcases h.eq_or_lt with g|g
  · rw [g]
    exact t.2
  exact t.1 j (N.lt_next_iff.mp g)

end Passage
end Interval
end IU1636.Relative
