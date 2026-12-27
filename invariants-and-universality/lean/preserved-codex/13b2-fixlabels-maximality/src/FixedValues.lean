import FixedTransport
/-! The assigned ordered pair itself is forced to belong to the literal
union name. This uses the support of that name and agreement of checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.FixLabels
variable {V : ZFCModel.{0}}

variable {G : Set V.obj} {a b x y X : V.obj}

noncomputable def pairEnv (V : ZFCModel.{0}) (x y : V.obj) : ℕ → V.obj :=
  push (label V (V.ordered x y)) (V.env (unionName V))

def ForcesValue (V : ZFCModel.{0}) (a x y : V.obj) :=
  Forces (first V) (pairEnv V x y) (.mem 0 1) a

theorem forces_value (v : Valid V a) (h : V.atPair a x y) : ForcesValue V a x y := by
  obtain ⟨T,t,u⟩ := (union_exists V).choose_spec
  obtain ⟨c,k,e⟩ := u.2.1 (V.ordered x y) a ((product_entry t _ _).mpr (inputs v h)) v h
  change InName (first V) a (label V (V.ordered x y)) (unionName V)
  exact ⟨c,⟨a,IU11121.Forcing.self v,e⟩,
    (match_iff (pres V) v).mp (agree (pres V) v (label_checked V _) k)⟩

theorem read_value (g : Generic (first V) G) (ha : a ∈ G) (h : ForcesValue V a x y) :
    (Ext g).atPair (F g) ((emb g).j x) ((emb g).j y) := by
  have p := (g.truth (pairEnv V x y) (.mem 0 1)).mpr ⟨a,ha,h⟩
  change (Ext g).mem (g.name (label V (V.ordered x y))) (F g) at p
  rw [label_eval,(emb g).ordered] at p
  exact p

def Fixed (V : ZFCModel.{0}) (a X : V.obj) :=
  Valid V a ∧ ∀ x, V.mem x X →
    V.mem (V.app a x) (C V) ∧ V.atPair a x (V.app a x) ∧
      ForcesValue V a x (V.app a x)

theorem fixes (v : Valid V a) (h : ∀ x, V.mem x X → Has V a x) : Fixed V a X := by
  refine ⟨v,?_⟩
  intro x hx
  obtain ⟨y,e⟩ := h x hx
  have eq := V.laws.application _ _ _ e (fun z t => v.2.1 _ _ _ t e)
  rw [eq]
  exact ⟨(inputs v e).2,e,forces_value v e⟩

theorem Fixed.below (h : Fixed V a X) (l : Refines (first V) b a) :
    Fixed V b X ∧ ∀ x, V.mem x X →
      V.app b x = V.app a x ∧ V.atPair b x (V.app a x) ∧
        ForcesValue V b x (V.app a x) := by
  have e (x) (hx : V.mem x X) : V.atPair b x (V.app a x) :=
    l.2.2 _ (h.2 _ hx).2.1
  have v : Valid V b := l.1
  refine ⟨fixes v (fun _ hx => ⟨_,e _ hx⟩),?_⟩
  intro x hx
  exact ⟨V.laws.application _ _ _ (e x hx) (fun _ t => v.2.1 _ _ _ t (e x hx)),
    e x hx,IU11121.Forcing.monotone _ (pairEnv V x (V.app a x)) (.mem 0 1) (h.2 x hx).2.2 l⟩

theorem Fixed.value (h : Fixed V a X) (g : Generic (first V) G) (ha : a ∈ G)
    (x : V.obj) (hx : V.mem x X) :
    (Ext g).atPair (F g) ((emb g).j x) ((emb g).j (V.app a x)) ∧
    (Ext g).app (F g) ((emb g).j x) = (emb g).j (V.app a x) :=
  ⟨read_value g ha (h.2 _ hx).2.2,f_at g ha (h.2 _ hx).2.1⟩

end IU13B2.Dyadic.FixLabels
