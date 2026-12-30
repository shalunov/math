import FirstJump.Coding.Internal.Choice
import FirstJump.AttainmentInternal

/-! The schedule selected by the internal grid feeds the very same
coded input into the closed family and the representative predicate.
All uniformity below is in the coding map on the two input tapes. -/

open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.AttainmentInternal FirstJump.Coding.Internal
noncomputable section
namespace FirstJump.CodingReceiver
universe u
variable {M : Model.{u}}
variable {H : N M → Real M → N M → Fn M}
variable {L : Real M → Real M → Prop} {F : Graph M}

theorem code_in_model (h : GridDef H) : CodeInModel (v (plan H)) :=
  fun a b => vD (FnV.fixed (clock h).inside) a b

theorem continuous (h : GridDef H) : ContinuousCode (v (plan H)) :=
  fun _ _ n => ⟨ev (pos (plan H) n),fun _ _ a b => limit_local (clock h) a b⟩

/-- The base is fixed before the outer tape. -/
theorem degree_cone (h : GridDef H) :
    RR.Internal.OnCone (fun x => ∀ R,
      IU823FO.degree (v (plan H) x R) = IU823FO.degree (join x R)) :=
  FirstJump.Coding.Internal.degree _ (clock h).inside

theorem above (h : GridDef H) (x R : Real M) : TLe x (v (plan H) x R) :=
  (join_l x R).trans (join_le_v (clock h).inside x R)

theorem random (h : GridDef H) {x R z : Real M} (r : MartinLof (v (plan H) x R) z) :
    MartinLof (join x R) z :=
  fun p W t => r p W (Computes.trans (join_le_v (clock h).inside x R) t)

def coded (H : N M → Real M → N M → Fn M) (L : Real M → Real M → Prop) : Graph M :=
  fun x R z => L (v (plan H) x R) z

theorem coded_def (h : GridDef H) (d : PredicateInModel L) : InModel (coded H L) :=
  codedD d (code_in_model h)

theorem coded_compact (h : GridDef H) (c : Compact (fun X _ z => L X z)) :
    Compact (coded H L) :=
  codedC c (continuous h)

theorem coded_predicate (h : GridDef H) (d : PredicateInModel L) (x : Real M) :
    PredicateInModel (fun R u => L (v (plan H) x R) u) :=
  fun a b => coded_def h d (RV.const x) a b

theorem pulled_def (h : GridDef H) (d : PredicateInModel L) (df : InModel F) :
    InModel (Pulled (coded H L) F) :=
  pulledD (coded_def h d) df

theorem pulled_compact (h : GridDef H) (d : PredicateInModel L) (df : InModel F)
    (c : Compact (fun X _ z => L X z)) (cf : Compact F) :
    Compact (Pulled (coded H L) F) :=
  pulledC (coded_def h d) df (coded_compact h c) cf

/-- The scalar graph takes the first coefficient tape of the outer pair. -/
def coefficient (F : Graph M) : Graph M := fun R z m => F (leftTape R) z m

theorem coefficient_def (d : InModel F) : InModel (coefficient F) :=
  fun r z m => d (leftD r) z m

theorem coefficient_compact (c : Compact F) : Compact (coefficient F) := by
  intro R z m h
  apply c (leftTape R) z m
  intro n
  obtain ⟨s,u,t,p,r,a,b⟩ := h (ev n)
  exact ⟨_,u,t,p,(splitAgree r).1,a.mono (leP _ _),b.mono (leP _ _)⟩

def graph (H : N M → Real M → N M → Fn M) (L : Real M → Real M → Prop)
    (F : Graph M) : Graph M := Pulled (coded H L) (coefficient F)

theorem graph_def (h : GridDef H) (d : PredicateInModel L) (df : InModel F) :
    InModel (graph H L F) :=
  pulled_def h d (coefficient_def df)

theorem graph_compact (h : GridDef H) (d : PredicateInModel L) (df : InModel F)
    (c : Compact (fun X _ z => L X z)) (cf : Compact F) :
    Compact (graph H L F) :=
  pulled_compact h d (coefficient_def df) c (coefficient_compact cf)

theorem coefficient_le (R : Real M) : TLe (leftTape R) R := by
  have h := join_l (leftTape R) (rightTape R)
  rwa [rejoin] at h

/-- Given the scalar order and random-preimage laws, every section
has a random least point and its image is the selected minimum.
The lower bound on the coded degree suffices for this step. -/
theorem sections (h : GridDef H) {B x : Real M} (hx : TLe B x)
    {t : Real M → Real M}
    (minimum : ∀ y, TLe B y → Least (L y) (t y) ∧ MartinLof y (t y))
    (order : ∀ o r, TLe r o → ∀ a b c e, MartinLof o b → Earlier a b →
      F r a c → F r b e → Earlier c e)
    (pre : ∀ o r, TLe r o → ∀ y, MartinLof o y → ∃ w, MartinLof o w ∧ F r w y)
    (R : Real M) :
    ∃ z, Least (graph H L F x R) z ∧ MartinLof (join x R) z ∧
      F (leftTape R) z (t (v (plan H) x R)) := by
  obtain ⟨l,p⟩ := minimum _ (hx.trans (above h x R))
  have a := (coefficient_le R).trans (join_r x R)
  exact pulled_minimum (K:=coded H L) (F:=coefficient F) (order _ _ a)
    l (pre _ _ a _ (random h p))

/-- On an attaining tape, section uniqueness identifies the original
scalar relation without choosing a branch of a binary expansion. -/
theorem attained {t : Real M → Real M} {x z r u : Real M}
    (sections : ∀ R, ∃ w, Least (graph H L F x R) w ∧ MartinLof (join x R) w ∧
      F (leftTape R) w (t (v (plan H) x R)))
    (a : Least (graph H L F x (join r u)) z) :
    F r z (t (v (plan H) x (join r u))) := by
  obtain ⟨_,l,_,p⟩ := sections (join r u)
  rwa [left_join,l.unique a] at p

end FirstJump.CodingReceiver
