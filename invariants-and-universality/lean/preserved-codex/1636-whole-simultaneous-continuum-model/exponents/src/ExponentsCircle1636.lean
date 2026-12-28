import ExponentsResidues1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Exponents
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' : Point G} {i' j' k' l' : V.N}

def topN (V : ZFCModel.{0}) (x : V.obj) := N.read V (π₀ V x)
def botN (V : ZFCModel.{0}) (x : V.obj) := (N.read V (π₁ V x)).next

theorem bot_pos (V : ZFCModel.{0}) (x : V.obj) : 0 < botN V x := N.pos (N.next_ne _)

theorem topD {f : 𝒳 → V.obj} (a : DF 𝒞 f) : DN 𝒞 (fun t => topN V (f t)) :=
  DN.read (fieldDF V false a)
theorem botD {f : 𝒳 → V.obj} (a : DF 𝒞 f) : DN 𝒞 (fun t => botN V (f t)) :=
  (DN.read (fieldDF V true a)).next

theorem represent (x d : V.N) (h : 0 < d) :
    ∃ t, V.mem t (sq V V.omega) ∧ topN V t = x ∧ botN V t = d := by
  obtain ⟨p,rfl⟩ := (N.pred d).resolve_left h.ne'
  exact ⟨_,pair_mem x.nat p.nat, by simp [topN], by simp [botN]⟩

theorem crossDP {a b c d : 𝒳 → V.N} (ha : DN 𝒞 a) (hb : DN 𝒞 b) (hc : DN 𝒞 c)
    (hd : DN 𝒞 d) : DP 𝒞 (fun t => Cross (a t) (b t) (c t) (d t)) := by
  unfold Cross Modulo
  apply DP.exN
  apply DP.exN
  exact DP.eqN ((ha.mul hd).up.up.add ((DN.read (DF.here1)).mul (hb.mul hd).up.up))
    ((hc.mul hb).up.up.add ((DN.read (DF.here _)).mul (hb.mul hd).up.up))

def fraction (x d : V.N) :=
  collect V fun t => V.mem t (sq V V.omega) ∧ Cross x d (topN V t) (botN V t)

theorem fraction_iff (x d : V.N) (t : V.obj) :
    V.mem t (fraction x d) ↔ V.mem t (sq V V.omega) ∧ Cross x d (topN V t) (botN V t) :=
  collect_iff (V.defineSet _ _ (crossDP (DN.const _ x) (DN.const _ d)
    (topD (DF.input V)) (botD (DF.input V)))) t

theorem fractionD {a b : 𝒳 → V.N} (ha : DN 𝒞 a) (hb : DN 𝒞 b) :
    DF 𝒞 (fun t => fraction (a t) (b t)) :=
  collect_df (fun x t => V.mem t (sq V V.omega) ∧ Cross (a x) (b x) (topN V t) (botN V t))
    ((DP.mem (DF.here _) (DF.const _ _)).both (crossDP ha.up hb.up
      (topD (DF.here _)) (botD (DF.here _)))) (fun _ => ⟨_,fraction_iff _ _⟩)

theorem same {x y p r : V.N} (hp : 0 < p) (hr : 0 < r) :
    fraction x p = fraction y r ↔ Cross x p y r := by
  constructor
  · intro e
    obtain ⟨t,a,b,c⟩ := represent y r hr
    have f := fraction_iff x p t
    rw [e,fraction_iff,b,c] at f
    exact (f.mp ⟨a,Cross.refl _ _⟩).2
  intro h
  apply V.laws.ext
  intro s
  rw [fraction_iff,fraction_iff]
  exact and_congr Iff.rfl ⟨fun g => h.symm.trans g hp,fun g => h.trans g hr⟩

structure Chart (V : ZFCModel.{0}) where
  U : V.obj
  I : V.obj
  count : V.AtMost U V.omega
  mem : ∀ (x d : V.N), 0 < d → V.mem (fraction x d) U
  read : ∀ ⦃x⦄, V.mem x U → fraction (topN V (V.ev I x)) (botN V (V.ev I x)) = x

theorem chart (V : ZFCModel.{0}) : Nonempty (Chart V) := by
  have h : InternalFn V (fun x => fraction (topN V x) (botN V x)) :=
    fun d => fractionD (topD d) (botD d)
  obtain ⟨U,u,a⟩ := image_family (φ:=fun x => fraction (topN V x) (botN V x)) h (sq V V.omega)
  obtain ⟨r,s⟩ := V.defineRel U (sq V V.omega)
    (fun x t => fraction (topN V t) (botN V t) = x)
    (DP.eq (h (DF.here _)) DF.here1)
  obtain ⟨I,m,w⟩ := select s (fun x e => (u _).mp e)
  refine ⟨U,I,IU16410.ZFCModel.trans a (product_low (cross_spec V _ _) (omegaInf V)
    (V.refl_bound _) (V.refl_bound _)),?_,?_⟩
  · intro x d hd
    obtain ⟨t,b,c,f⟩ := represent x d hd
    exact (u _).mpr ⟨_,b,by rw [c,f]⟩
  intro x hx
  rw [ev_map m hx]
  exact w _ hx

end Exponents
end Interval
end IU1636.Relative
