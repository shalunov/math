import RR.ModelNeighborhood

/-! If every positive box about Z had mass above one dyadic floor,
take a true box with least rounded-up charge. Inside it, any refinement
incompatible with a true refinement has at most one unit of charge.
The mass code would then enumerate all of Z using strict margins. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.OpenMass
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {B R Z U V W b : Real M} {e m n a t u v w l : N M}

theorem cheapest (Z U : Real M) (e t : N M)
    (large : ∀ w, Shows w Z → ¬AtMost U (cp e w) t 1) :
    ∃ w a, Shows w Z ∧ AtMost U (cp e w) t (S a) ∧
      ∀ v, Shows v Z → ¬AtMost U (cp e v) t a := by
  let P := fun a => ∃ w, Shows w Z ∧ AtMost U (cp e w) t a
  have d : LocalPred M P := by
    intro Γ A i h
    apply D.exN
    let r := Num.norm (V.last A)
    exact (showsD r (RV.const Z)).and (OpenMass.costD U ((Num.const _).cp r) t h.up)
  have y : Shows 0 Z := fun i l => (lt0 _ (by rwa [lo_zero] at l)).elim
  obtain ⟨k,⟨w,v,h⟩,c⟩ := IU823FO.Machine.least (P:=P) (d (Num.norm (V.root M)))
    ⟨_,0,y,full _ _ _⟩
  rcases casesN k with rfl|⟨a,rfl⟩
  · exact (large w v (fun n => ll (h n) (stretch_mono _ (zle _)))).elim
  exact ⟨w,a,v,h,fun i j u => c a (next _) ⟨i,j,u⟩⟩

def query (e w t i n : N M) :=
  compareAt (Chart.row (cp e (extra w (compareAt i 1 1 n)))) 1 1 t

def isolate (e w t : N M) : Op M where
  live z := z = z
  need z := only (query e w t (lo z) (hi z))
  test := Check.eq ident ident
  asks := onlyPC (comparePC (rowPC ((kon e).pair (extraPC (kon w)
    (comparePC ident.left (kon 1) (kon 1) ident.right)))) (kon 1) (kon 1) (kon t))

theorem isolated (b U : Real M) (e w t i : N M) :
    bit (Listing.run (isolate e w t) (law b U)) i = 1 ↔
    ∃ n, ¬AtMost U (cp e (extra w (compareAt i 1 1 n))) t 1 := by
  rw [listed]
  apply exists_congr
  intro n
  simp only [Fires,isolate,lo_cp,hi_cp,true_and,only_spec]
  exact strict_mass _ _ _ _ _

theorem atom_decoder (catalogue : Catalog W U) (target : Coordinates Z)
    (samples : ∀ x, Coordinates (draw W e x))
    (large : ∀ w, Shows w Z → ¬AtMost U (cp e w) t 1) (b : Real M) :
    Below Z (law b U) := by
  obtain ⟨w,a,v,h,c⟩ := cheapest Z U e t large
  refine ⟨isolate e w t,?_⟩
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,isolated]
  constructor
  · rintro ⟨n,k⟩
    apply Classical.byContradiction
    intro bad
    have y := (target.locate i 0 1 n (next 0)).resolve_left
      (fun z => bad ((target.origin i n).mp z))
    have j := c (extra w (compareAt i 0 1 n)) ((extra_spec _ _ _).mpr ⟨v,y⟩)
    have inc (z : N M) : ∀ x, OpenAt U (cp e (extra w z)) x → OpenAt U (cp e w) x := by
      intro x l
      exact (catalogue _ _ _).mpr ((extra_spec _ _ _).mp ((catalogue _ _ _).mp l)).1
    apply k
    apply residue (inc _) (inc _) _ h j
    intro x d f
    exact (samples x).separate i 1 n
      ((extra_spec _ _ _).mp ((catalogue _ _ _).mp f)).2
      ((extra_spec _ _ _).mp ((catalogue _ _ _).mp d)).2
  intro x
  obtain ⟨n,u⟩ := target.margin i x
  exact ⟨n,large _ ((extra_spec _ _ _).mpr ⟨v,u⟩)⟩

theorem small_box (catalogue : Catalog W U) (target : Coordinates Z)
    (samples : ∀ x, Coordinates (draw W e x)) (high : ¬Below Z (law b U)) (t : N M) :
    ∃ w, Shows w Z ∧ AtMost U (cp e w) t 1 := by
  apply Classical.byContradiction
  intro bad
  exact high (atom_decoder catalogue target samples (t:=t)
    (fun _ v h => bad ⟨_,v,h⟩) b)

/-- The positive tests of a point strictly above the law record define
neighborhoods of vanishing mass at each coordinate law. -/
theorem vanish (catalogue : Catalog W U) (target : Coordinates Z)
    (samples : ∀ e, e < l → ∀ x, Coordinates (draw W e x))
    (high : ¬Below Z (law b U)) (code : Neighborhoods W Z V) :
    Radius.Vanishes V l := by
  intro e h t
  obtain ⟨w,s,d⟩ := small_box catalogue target (samples e h) high t
  obtain ⟨k,z⟩ := fits w
  refine ⟨k,fun i p => ?_⟩
  exact mono (U:=V) (u:=cp i e) (fun x v => (catalogue _ _ _).mpr
    (z i p _ _ s ((code _ _ _).mp v))) d

/-- The first reduction identifies the represented target as too high.
The remaining radius computation uses the strict comparisons in the
neighborhood mass table. -/
theorem no_atom_radius (catalogue : Catalog W U) (target : Coordinates Z)
    (samples : ∀ e, e < l → ∀ x, Coordinates (draw W e x))
    (readR : Below R Z) (low : Below (law b U) B) (high : ¬Below R B)
    (code : Neighborhoods W Z V) (v : N M) :
    let I := Listing.run (boxes l v) (law b V)
    let out := Listing.run (radiusProgram l v) (law b V)
    (∀ t u p, bit out (cp v (cp t (cp u p))) = 1 ↔ Radius.CutAt I v t u p) ∧
    Radius.CutAt I v 0 0 0 ∧ (∀ u p, Radius.CutAt I v 0 u p → ¬Radius.CutAt I v 1 u p) ∧
    (∀ x y p, x < y → Radius.CutAt I v 0 x p ∨ Radius.CutAt I v 1 y p) ∧
    ∃ j, (¬Radius.CutAt I v 0 1 j) ∧ ∃ a k, a < pow k ∧ Radius.Ceiling V l j (plus v k) a :=
  law_radius (vanish catalogue target samples
    (fun u => high (through readR (through u low))) code) v b

end RR.Internal.OpenMass
