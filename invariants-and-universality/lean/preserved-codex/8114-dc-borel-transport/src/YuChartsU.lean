import YuPrinciples

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

/-- A standard Borel presentation names each element of an arbitrary
internal set by an element of a Borel subset of Cantor space. The
injection is an actual graph. Its image, with its Borel code, is part
of the presentation. Functions are read only at elements of X. -/
structure Presentation (M : Model.{u}) where
  X : M.obj
  name : M.obj → Real M
  graph : ∃ G, ∀ z, M.mem z G ↔ ∃ a, M.mem a X ∧ z = M.ordered a (name a).v
  injective : ∀ a b, M.mem a X → M.mem b X → name a = name b → a = b
  image : Coded (cant M) (fun r => ∃ a, M.mem a X ∧ name a = r)

namespace Presentation
variable (L : Presentation M)

def Related (L : Presentation M) (E : M.obj) (x y : Real M) :=
  ∃ a b, M.mem a L.X ∧ M.mem b L.X ∧ L.name a = x ∧ L.name b = y ∧ M.mem (M.ordered a b) E

def Section (L : Presentation M) (P : M.obj) (x y : Real M) :=
  ∃ a, M.mem a L.X ∧ L.name a = x ∧ M.mem (M.ordered a y.v) P

structure CBER (E : M.obj) : Prop where
  pairs : ∀ z, M.mem z E → ∃ a b, M.mem a L.X ∧ M.mem b L.X ∧ z = M.ordered a b
  reflexive : ∀ a, M.mem a L.X → M.mem (M.ordered a a) E
  symmetric : ∀ a b, M.mem (M.ordered a b) E → M.mem (M.ordered b a) E
  transitive : ∀ a b c, M.mem (M.ordered a b) E → M.mem (M.ordered b c) E →
    M.mem (M.ordered a c) E
  borel : Coded (sq M) (fun p => L.Related E p.1 p.2)
  countable : ∀ r, AtMostCountable M (L.Related E r)

structure PositiveField (P : M.obj) : Prop where
  pairs : ∀ z, M.mem z P → ∃ a, M.mem a L.X ∧ ∃ y : Real M, z = M.ordered a y.v
  borel : Coded (sq M) (fun p => L.Section P p.1 p.2)
  mass : ∀ a, M.mem a L.X → Positive (fun y : Real M => M.mem (M.ordered a y.v) P)

def Selects (E P : M.obj) (v : Real M → Real M) :=
  RealMap v ∧
  (∃ G, ∀ z, M.mem z G ↔ ∃ a, M.mem a L.X ∧ z = M.ordered a (v (L.name a)).v) ∧
  (∀ a, M.mem a L.X → M.mem (M.ordered a (v (L.name a)).v) P) ∧
  ∀ a b, M.mem a L.X → M.mem b L.X → M.mem (M.ordered a b) E →
    degree (v (L.name a)) = degree (v (L.name b))

theorem name_def (L : Presentation M) :
    ∃ g : M.obj → Real M, Internal g ∧ ∀ a, M.mem a L.X → g a = L.name a := by
  obtain ⟨G,h⟩ := L.graph
  refine ⟨fun a => view M (read M G a),fun t => RV.view ((V.const _).rd t),fun a p => ?_⟩
  have e : read M G a = (L.name a).v := by
    apply pick_spec (p:=M.atPair G a) ((h _).mpr ⟨a,p,rfl⟩)
    intro b u
    obtain ⟨c,_,w⟩ := (h _).mp u
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) w
    rfl
  simp only [e,view_eq]

theorem graph_of_map {v : Real M → Real M} (h : RealMap v) :
    ∃ G, ∀ z, M.mem z G ↔ ∃ a, M.mem a L.X ∧ z = M.ordered a (v (L.name a)).v := by
  obtain ⟨g,d,q⟩ := L.name_def
  obtain ⟨G,w⟩ := replace L.X ((V.root M).ord (h.1.graph (d (V.root M))))
  refine ⟨G,fun z => (w z).trans (exists_congr fun a => ?_)⟩
  by_cases t : M.mem a L.X
  · change (M.mem a L.X ∧ z = M.ordered a (v (g a)).v) ↔ _
    rw [q a t]
  simp only [t,false_and]

end Presentation

def Uniform (M : Model.{u}) :=
  ∀ (L : Presentation M) (E P : M.obj), L.CBER E → L.PositiveField P → ∃ v, L.Selects E P v

def allReals (dc : DC M) : Presentation M where
  X := M.power M.omega
  name := view M
  graph := replace (M.power M.omega) ((V.root M).ord (RV.view (V.root M)).v)
  injective := by
    intro a b h k t
    let r : Real M := ⟨a,(M.power_spec _ _).mp h⟩
    let s : Real M := ⟨b,(M.power_spec _ _).mp k⟩
    change view M r.v = view M s.v at t
    rw [view_eq,view_eq] at t
    exact congrArg Real.v t
  image := coded_congr _ (fixed dc (cant M) True)
    fun r => iff_true_intro ⟨r.v,(M.power_spec _ _).mpr r.sub,view_eq r⟩

theorem all_related (dc : DC M) (E : M.obj) (r s : Real M) :
    (allReals dc).Related E r s ↔ M.mem (M.ordered r.v s.v) E := by
  refine ⟨?_,fun t => ⟨r.v,s.v,(M.power_spec _ _).mpr r.sub,(M.power_spec _ _).mpr s.sub,
    view_eq r,view_eq s,t⟩⟩
  rintro ⟨a,b,h,k,rfl,rfl,t⟩
  let x : Real M := ⟨a,(M.power_spec _ _).mp h⟩
  let y : Real M := ⟨b,(M.power_spec _ _).mp k⟩
  change M.mem (M.ordered (view M x.v).v (view M y.v).v) E
  rw [view_eq,view_eq]; exact t

theorem all_section (dc : DC M) (P : M.obj) (r s : Real M) :
    (allReals dc).Section P r s ↔ M.mem (M.ordered r.v s.v) P := by
  refine ⟨?_,fun t => ⟨r.v,(M.power_spec _ _).mpr r.sub,view_eq r,t⟩⟩
  rintro ⟨a,h,rfl,t⟩
  let x : Real M := ⟨a,(M.power_spec _ _).mp h⟩
  change M.mem (M.ordered (view M x.v).v s.v) P
  rw [view_eq]; exact t

end IU8114.Transport
