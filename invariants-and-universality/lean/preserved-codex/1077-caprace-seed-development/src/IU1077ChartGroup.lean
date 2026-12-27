import IU1077ChartPaths
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Route

variable {u v w : V}
abbrev Based := Ar .a .a

def stem : (v : V) → Route .a v
  | .a => .stay .a
  | .b => .go .ab
  | .c i => .go (.ac i)

def wrap (p : Ar u v) : Based :=
  cat (cls (stem u)) (cat p (cls (rev (stem v))))
def unwrap (u v : V) (p : Based) : Ar u v :=
  cat (cls (rev (stem u))) (cat p (cls (stem v)))

theorem adjacent (r : Ar u v) (p : Route w v) :
    cat (cat r (cls (rev p))) (cls p) = r := by
  rw [cat_assoc,rev_cat,cat_unit]

theorem unwrap_wrap (p : Ar u v) : unwrap u v (wrap p) = p := by
  unfold unwrap wrap
  rw [cat_assoc (cls (stem u)),adjacent,← cat_assoc,rev_cat,unit_cat]

theorem wrap_inj : Injective (wrap (u := u) (v := v)) :=
  LeftInverse.injective (fun p => unwrap_wrap p)

theorem wrap_based (p : Based) : wrap p = p := by
  change cat (unit _) (cat p (unit _)) = _
  rw [cat_unit,unit_cat]

theorem wrap_cat (p : Ar u v) (q : Ar v w) :
    wrap (cat p q) = wrap p * wrap q := by
  change _ = cat (wrap p) (wrap q)
  unfold wrap
  rw [cat_assoc,cat_assoc,cat_assoc,← cat_assoc (cls (rev (stem v))),rev_cat,unit_cat]

theorem wrap_unit (v : V) : wrap (unit v) = 1 := by
  unfold wrap
  rw [unit_cat,cat_rev]
  rfl

theorem span (e : Edge) : cat (cls (stem e.src)) (cls (go e)) = cls (stem e.dst) := by
  cases e with
  | ab => exact unit_cat _
  | ac _ => exact unit_cat _
  | bc i => exact cls_eq.mpr (.triangle i)

theorem wrap_go (e : Edge) : wrap (cls (go e)) = 1 := by
  rw [wrap,← cat_assoc,span,cat_rev]
  rfl
theorem wrap_back (e : Edge) : wrap (cls (back e)) = 1 := by
  have h := congrArg wrap (cat_rev (go e))
  rw [wrap_cat,wrap_go,one_mul,wrap_unit] at h
  exact h

def vertexHom (v : V) : v.K →* Based where
  toFun x := wrap (cls (change v x))
  map_one' := (congrArg wrap (cls_eq.mpr (.identity v))).trans (wrap_unit v)
  map_mul' g h := by
    rw [← wrap_cat]
    exact congrArg wrap (cls_eq.mpr (Hom.product v g h).symm)

theorem edge_glue (e : Edge) (g : e.K) :
    vertexHom e.src (e.startInc g) = vertexHom e.dst (e.endInc g) := by
  have h : cat (cls (change _ (e.startInc g))) (cls (go e)) =
      cat (cls (go e)) (cls (change _ (e.endInc g))) := cls_eq.mpr (.slide e g)
  have hh := congrArg wrap h
  rw [wrap_cat,wrap_go,mul_one,wrap_cat,wrap_go,one_mul] at hh
  exact hh

def readClass : Ar u v → E :=
  Quotient.lift weight (fun _ _ h => Hom.weight_eq h)

theorem read_cat (p : Ar u v) (q : Ar v w) :
    readClass (cat p q) = readClass p * readClass q := by
  induction p,q using Quotient.inductionOn₂
  rfl

def endHom : Based →* E where
  toFun := readClass
  map_one' := rfl
  map_mul' := read_cat

theorem read_wrap (p : Ar u v) : endHom (wrap p) = readClass p := by
  have h (s : V) : readClass (cls (stem s)) = 1 := by cases s <;> rfl
  have h' (s : V) : readClass (cls (rev (stem s))) = 1 := by cases s <;> rfl
  change readClass (wrap p) = _
  rw [wrap,read_cat,read_cat,h,h',mul_one,one_mul]

theorem end_vertex (v : V) (g : v.K) : endHom (vertexHom v g) = g.val :=
  read_wrap (cls (change v g))

end Route

end
end IU1077.Cap.Development
