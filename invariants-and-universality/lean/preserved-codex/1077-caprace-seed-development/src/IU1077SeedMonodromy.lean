import IU1077HomotopyLift
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Incidence
open Route

def base : Node ρ := node ρ .a 1
def origin : Node up := node up .a 1
def over (g : Seed) : Node up := node up .a g.val
theorem project_origin : project origin = base := by rw [origin,project_node,map_one,base]
theorem project_over (g : Seed) : project (over g) = base := by
  rw [over,project_node,(mem_seed _).mp g.property,base]

theorem over_injective : Injective over := by
  intro a b h
  exact Subtype.ext (deck_coordinates .a h
    (((mem_seed _).mp a.property).trans ((mem_seed _).mp b.property).symm))

abbrev Loop := {p : List (Dart ρ) // Travel ρ base base p}
def stopAt (p : Loop) (g : Seed) :=
  ∃ r, Travel up origin (over g) r ∧ r.map projectEdge = p.val

/-- Lift any loop at the distinguished vertex. Its last chamber is
chosen in the frame above the identity vertex, not just above an
arbitrary representative of the same finite coset. -/
theorem endpoint_exists (p : Loop) : ∃! g, stopAt p g := by
  obtain ⟨y,r,hy,hr,he⟩ := lift_path p.property origin project_origin
  obtain ⟨g,⟨hg,hg'⟩,_⟩ := lift_frame (show project y = node ρ .a 1 from hy)
  let s : Seed := ⟨g,(mem_seed _).mpr hg'⟩
  have hs : over s = y := hg
  rw [← hs] at hr
  refine ⟨s,⟨r,hr,he⟩,?_⟩
  rintro t ⟨w,hw,hw'⟩
  exact over_injective (lift_unique hw hr (hw'.trans he.symm)).1

def terminal (p : Loop) : Seed := (endpoint_exists p).choose
theorem terminal_spec (p : Loop) : stopAt p (terminal p) := (endpoint_exists p).choose_spec.1

theorem loops_iff (p q : Loop) :
    Move ρ base base p.val q.val ↔ terminal p = terminal q := by
  obtain ⟨r,hr,he⟩ := terminal_spec p
  obtain ⟨s,hs,hf⟩ := terminal_spec q
  have hh := lift_endpoint hr hs
  rw [project_origin,project_over,he,hf] at hh
  exact hh.trans over_injective.eq_iff

def concatenateLoops (p q : Loop) : Loop :=
  ⟨p.val ++ q.val,.chain p.property q.property⟩

theorem deck_trace (a : Seed) (p : List (Dart up)) :
    (p.map (translateEdge up a.val)).map projectEdge = p.map projectEdge := by
  rw [List.map_map]
  apply List.map_congr_left
  intro d _
  obtain ⟨e,s,g,rfl⟩ := every_dart up d
  rw [comp_apply,translate_dart,project_dart,project_dart,map_mul,
    (mem_seed _).mp a.property,one_mul]

theorem terminal_mul (p q : Loop) :
    terminal (concatenateLoops p q) = terminal p * terminal q := by
  obtain ⟨r,hr,he⟩ := terminal_spec p
  obtain ⟨s,hs,hf⟩ := terminal_spec q
  have ht := hs.translated (terminal p).val
  rw [origin,over,translate_node,translate_node,mul_one] at ht
  apply (endpoint_exists _).unique (terminal_spec _)
  refine ⟨_,.chain hr ht,?_⟩
  rw [List.map_append,he,deck_trace,hf]
  rfl

theorem terminal_onto : Surjective terminal := by
  intro g
  obtain ⟨r,hr⟩ := connected up surjective_id origin (over g)
  have hp := hr.projected
  rw [project_origin,project_over] at hp
  exact ⟨⟨_,hp⟩,(endpoint_exists _).unique (terminal_spec _) ⟨r,hr,rfl⟩⟩

def loopSetoid : Setoid Loop where
  r p q := Move ρ base base p.val q.val
  iseqv := ⟨fun p => .same p.property,fun h => .symm h,fun a b => .trans a b⟩

def Fundamental := Quotient loopSetoid
def classOf (p : Loop) : Fundamental := Quotient.mk loopSetoid p
def hol : Fundamental → Seed :=
  Quotient.lift (s := loopSetoid) terminal (fun p q h => (loops_iff p q).mp h)

theorem hol_bijective : Bijective hol := by
  constructor
  · intro u v
    induction u,v using Quotient.inductionOn₂ with
    | _ p q =>
      exact fun h => Quotient.sound (s := loopSetoid) ((loops_iff p q).mpr h)
  intro g
  obtain ⟨p,hp⟩ := terminal_onto g
  exact ⟨classOf p,hp⟩

def emptyLoop : Loop := ⟨[],.idle _⟩
def concatenateClasses : Fundamental → Fundamental → Fundamental :=
  Quotient.map₂ (sa := loopSetoid) (sb := loopSetoid) (sc := loopSetoid)
    concatenateLoops (fun _ _ hp _ _ hq => Move.chain hp hq)
theorem hol_mul (p q : Fundamental) :
    hol (concatenateClasses p q) = hol p * hol q := by
  induction p,q using Quotient.inductionOn₂ with
  | _ p q => exact terminal_mul p q

theorem terminal_empty : terminal emptyLoop = 1 :=
  (endpoint_exists _).unique (terminal_spec _) ⟨[],.idle _,rfl⟩

end Incidence

end
end IU1077.Cap.Development
