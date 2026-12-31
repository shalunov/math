import MartinLR.Recovery.VertexPrice
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Consumer Chart Listing.Lottery Listing.Lottery.Shift Listing.Lottery.Shift.Energy
open FirstJump.Majorants.Internal (Coherent quoteD limitD)
open FirstJump.Majorants.Internal.L2
variable {f : Fn M} {W₀ : Γ → Fn M} {a d q p l : N M} {L : Γ → N M}

open FirstJump.Coding.Internal (Majorant GridDef Clock stateParent stateD state_rep vd)
open FirstJump.Majorants.Internal (Converges converges small_exception)
variable {Z : N M → Fn M} {H : N M → Real M → N M → Fn M}
variable {s₀ : Fn M} {T : Real M → Fn M}

def vertex (s : Fn M) (i : N M) := stateParent s (lo i) (hi i)

theorem vertexD (e : Inside s₀) (i : Num A I) :
    RV A (fun z => vertex s₀ (I z)) := stateD (FnV.fixed e) i.lo i.hi

theorem vertex_at (e : Clock s₀) (d : N M) (x r : Real M) :
    ∃ i, vertex s₀ i = vd s₀ d x r := by
  refine ⟨cp d (FirstJump.Coding.Internal.stateWord s₀ d x r),?_⟩
  rw [vertex,lo_cp,hi_cp]
  exact (state_rep e d x r).2.1

theorem convergesD (f : FnV A W₀) (x : RV A X) :
    D A (fun z => Converges (W₀ z) (X z)) := by
  apply D.allN
  apply D.allN
  apply D.exN
  exact bandD f.up.up.up (Num.norm (V.last A)).up.up (Num.norm (V.last A.up)).up
    (Num.norm (V.last A.up.up)) x.up.up.up

theorem converges_ae (ad : AD M) (v : Brackets f) (u : Coherent f) (b : Rounding.Cube f) :
    AE (Converges f) := by
  obtain ⟨U,e,h⟩ := small_exception ad v u b
  intro j
  exact ⟨U,(bound_iff _ _).mpr ((small_iff _).mp e _),fun x q =>
    not_not.mp fun p => q (converges v.inside b (h x (fun r => p (r _))))⟩

def Reliable (H : N M → Real M → N M → Fn M) (T : Real M → Fn M) (y h : Real M) :=
  FiniteSum H y h ∧ AE (fun z => Converges (T y) (insert h z))

theorem reliableD (a : GridDef H) (e : Graph T) (x : RV A X) (y : RV A Y) :
    D A (fun z => Reliable H T (X z) (Y z)) := by
  apply D.and (finite_sumD a x y)
  apply aeD
  exact convergesD (e x.up.up.up) (insertD y.up.up.up (RV.view (V.last A.up.up)))

theorem reliable_ae (ad : AD M) (a : Majorant H) (x : Real M) (v : Brackets (T x))
    (u : Coherent (T x)) (b : Rounding.Cube (T x)) :
    AE (Reliable H T x) :=
  (finite_sum_ae ad a x).both (section_ae ad (P:=Converges (T x))
    (fun z => convergesD (FnV.fixed v.inside) z) (converges_ae ad v u b))

theorem vertex_pieces (ad : AD M) (a : Majorant H) (e : Graph T)
    (v : ∀ x, Brackets (T x)) (u : ∀ x, Coherent (T x)) (b : ∀ x, Rounding.Cube (T x))
    (t : Clock s₀) :
    ∃ U : Real M, Budget U ∧ ∀ j,
      (∀ d x r, Smooth (T (vd s₀ d x r)) (Kept U j)) ∧
      ∀ h, Kept U j h →
        (∀ d x r, Reliable H T (vd s₀ d x r) h) ∧
        ∀ d, S (S (S j)) ≤ d → Controlled H d h := by
  let Z := fun i => T (vertex s₀ i)
  let G := fun i => Reliable H T (vertex s₀ i)
  have z : Indexed M Z := fun i => e (vertexD t.inside i)
  have g : ChoiceDef M G := fun i h => reliableD a.internal e (vertexD t.inside i) h
  have r : Region M (fun h => ∀ i, G i h) := by
    intro Γ A X x
    apply D.allN
    exact g (Num.norm (V.last A)) x.up
  have w : AE (fun h => ∀ i, G i h) := ae_all ad g
    (fun i => reliable_ae ad a (vertex s₀ i) (v _) (u _) (b _))
  obtain ⟨U,c,q⟩ := simultaneous ad a z (fun _ => v _) (fun _ => u _) (fun _ => b _) r w
  refine ⟨U,c,fun j => ⟨?_,fun h l => ⟨?_,((q j).2 h l).2⟩⟩⟩
  · intro d x r
    obtain ⟨i,p⟩ := vertex_at t d x r
    rw [←p]
    exact (q j).1 i
  intro d x r
  obtain ⟨i,p⟩ := vertex_at t d x r
  rw [←p]
  exact ((q j).2 h l).1 i
end MartinLR.Recovery.Hidden
