import Directed.Experiment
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

/-- A law class is tested on events of full measure. The common
dominating measure is implicit. The order is absolute continuity. -/
abbrev FullClass (M : Model.{u}) := (Real M → Prop) → Prop
def AC (c d : FullClass M) := ∀ E, Region M E → d E → c E

def outputLaw (V : Real M) (E : Real M → Prop) :=
  AE (fun Y => ∀ B, TLe B (join V Y) → E B)

def passed (V : Real M) (E : Real M → Prop) (i : N M) (Y : Real M) :=
  ∀ B, Finite.Implements (join V Y) i (bit B) → E B

/-- Every index of the randomized computation law gets positive
weight. The same null ideal results from simultaneous evaluation. -/
theorem output_iff {E : Real M → Prop} (ad : AD M) (r : Region M E) :
    outputLaw V E ↔ ∀ i, AE (passed V E i) := by
  constructor
  · exact fun h _ => h.mono fun _ a B u => a B (implement_le u)
  intro h
  have d : ChoiceDef M (passed V E) := by
    intro Γ A i x u v
    apply D.allR
    let b := RV.view (IU823FO.V.last A)
    exact (Program.implementsD ((RV.const V).join v.up) u.up b).imp (r b)
  exact (all_fair ad d h).mono fun Y a B u => by
    obtain ⟨i,w⟩ := Finite.compile u
    exact a i B w

theorem output_atom {E : Real M → Prop} (h : outputLaw V E) (b : TLe B V) : E B := by
  obtain ⟨Y,q⟩ := h.exists_mem
  exact q B (b.trans (join_l _ _))

theorem output_mono {E : Real M → Prop} (v : TLe V W) (h : outputLaw W E) : outputLaw V E :=
  h.mono fun _ a _ t => a _ (t.trans (join_le (v.trans (join_l _ _)) (join_r _ _)))

def baseLaw (J : Real M → M.obj) (C V : Real M) (E : Real M → Prop) :=
  outputLaw V (fun B => TLe C B → J B = J V → E B)

def Root (J : Real M → M.obj) (P B R : Real M) :=
  MartinLof P R ∧ J B = degree (join P R)

theorem High.root (h : High J P C) (v : TLe C V) : ∃ R, Root J P V R := by
  obtain ⟨r,t,g⟩ := h.2 V v
  exact ⟨r,random_down ((h.1.trans v).trans (le_jump _)) t,g⟩

namespace Design
variable (d : Design M)

/-- Common conditional class at one label. Quantifying over all roots
encodes a positive mixture on the countable root set. -/
def conditional (J : Real M → M.obj) (P B : Real M) (E : Real M → Prop) :=
  ∀ R, Root J P B R → d.eta B R E

/-- The explicit factorized class L_v ⋉ η of the printed record law. -/
def persistent (J : Real M → M.obj) (P C V : Real M) (E : Real M → Prop) :=
  baseLaw J C V (fun B => d.conditional J P B E)

theorem etaD {E : Real M → Prop} (e : Region M E) (u : RV A x) (v : RV A y) :
    D A (fun z => d.eta (x z) (y z) E) := by
  apply aeD (P:=fun z t => E (d.draw (x z) (y z) t))
  exact e (d.drawD u.up.up.up v.up.up.up (RV.view (IU823FO.V.last _)))

theorem conditionalD {E : Real M → Prop} (e : Region M E) (g : DegreeMap J)
    (P : Real M) : Region M (fun B => d.conditional J P B E) := by
  intro Γ A x a
  apply D.allR
  let r := RV.view (IU823FO.V.last A)
  exact ((mlD (RV.const P) r).and
    ((g.1.graph a.up).eq (V.degree ((RV.const P).join r)))).imp (d.etaD e a.up r)

theorem law_programs {E : Real M → Prop} (ad : AD M) (g : DegreeMap J) (e : Region M E) :
    d.persistent J P C V E ↔ ∀ i, AE (fun Y => ∀ B, Finite.Implements (join V Y) i (bit B) →
      TLe C B → J B = J V → ∀ R, Root J P B R → ∀ a b, AE (fun T =>
        E (d.outputs B R a b T).pack)) := by
  have r : Region M (fun B => TLe C B → J B = J V → d.conditional J P B E) :=
    fun x => (D.TLe (RV.const C) x).imp
      (((g.1.graph x).eq (IU823FO.V.const (J V))).imp (d.conditionalD e g P x))
  unfold persistent baseLaw
  rw [output_iff ad r]
  simp only [conditional,d.eta_iff ad e]
  rfl

theorem project {E : Real M → Prop} (h : High J P C) :
    d.persistent J P C V (fun x => E (fstTape x)) ↔ baseLaw J C V E := by
  constructor
  · intro g
    apply AE.mono g
    intro Y u B t a b
    obtain ⟨R,r⟩ := h.root a
    obtain ⟨z,w⟩ := (u B t a b R r).exists_mem
    rwa [draw_base] at w
  intro g
  apply AE.mono g
  intro Y u B t a b R _
  exact certain fun _ => by simp only [draw_base]; exact u B t a b

theorem higher_full {E : Real M → Prop} (b : TLe C B) (v : TLe B V) (l : J B = J V)
    (r : Root J P B R) (a : d.persistent J P C V E) : d.eta B R E :=
  output_atom a v b l R r

theorem higher (b : TLe C B) (v : TLe B V) (l : J B = J V) (r : Root J P B R) :
    AC (d.eta B R) (d.persistent J P C V) :=
  fun _ _ a => d.higher_full b v l r a

theorem monotone (u : TLe V W) (l : J V = J W) :
    AC (d.persistent J P C V) (d.persistent J P C W) := by
  intro E _ h
  exact (output_mono u h).mono fun _ t B v b e => t B v b (e.trans l)

theorem nonzero (h : High J P C) (v : TLe C V) :
    ¬d.persistent J P C V (fun _ => False) := by
  obtain ⟨R,r⟩ := h.root v
  intro g
  exact (d.higher_full v (TLe.refl V) rfl r g).exists_mem.choose_spec
end Design
end Directed
