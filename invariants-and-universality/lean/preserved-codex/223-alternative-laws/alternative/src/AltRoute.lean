import AltOperations
open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
open scoped Classical ENNReal
noncomputable section
namespace IU223.Alt

set_option maxHeartbeats 200000
set_option maxRecDepth 1000
variable {M : U} {Z : TransitiveZF M} {α : Type*} {A : Box Z α}
variable {I J : Type} {L : ListIndex Z I} {K : ListIndex Z J}


def route (Z : TransitiveZF M) (n : ℕ) (x : R M) : R M :=
  if h : ∃ y, link Z n x y then h.choose else x

theorem route_spec {n : ℕ} {x y : R M} (h : link Z n x y) : route Z n x = y := by
  unfold route
  rw [dite_eq_left (show ∃ z, link Z n x z from ⟨y,h⟩)]
  exact link_func (Exists.choose_spec _) h

theorem route_deg (Z : TransitiveZF M) (n : ℕ) (x : R M) :
    deg M (route Z n x).val = deg M x.val := by
  unfold route
  split
  · exact ((cover Z _ _).mp ⟨_,Exists.choose_spec ‹_›⟩).symm
  · rfl

theorem vroute {n : α → ℕ} {x : α → R M} (hn : Num A n)
    (hx : V A (fun a => real (x a).val)) :
    V A (fun a => real (route Z (n a) (x a)).val) := by
  have t := dlink (x:=fun a : α × R M => x a.1) (y:=Prod.snd) (hn.up _) (hx.up _) (V.snd A (Re Z))
  apply V.of_def (r:=fun a => route Z (n a) (x a)) (Re Z)
  apply (t.or (((D.some (Re Z) t).not.up (Re Z)).and ((V.snd A (Re Z)).eq (hx.up _)))).congr
  rintro ⟨a,y⟩
  change link Z (n a) (x a) y ∨ ((¬ ∃ z, link Z (n a) (x a) z) ∧ real y.val = real (x a).val) ↔
    real y.val = real (route Z (n a) (x a)).val
  rw [real_eq (x:=y) (y:=route Z (n a) (x a)),real_eq (x:=y) (y:=x a)]
  constructor
  · rintro (h|⟨h,e⟩)
    · exact (route_spec h).symm
    · rwa [route,dite_eq_right h]
  · rintro rfl
    by_cases h : ∃ z, link Z (n a) (x a) z
    · exact .inl (by rw [route,dite_eq_left h]; exact h.choose_spec)
    · exact .inr ⟨h,by rw [route,dite_eq_right h]⟩

structure Raw (K : ListIndex Z J) where
  get : J → R M → R M
  graph : V (K.box.prod (Re Z)) (fun a => real (get a.1 a.2).val)

theorem Raw.slice (f : Raw K) (j : J) : V (Re Z) (fun x => real (f.get j x).val) :=
  vpoint (p:=fun a => f.get a.1 a.2) f.graph j

theorem Raw.code (f : Raw K) {j : α → J} {x : α → R M}
    (hj : V A (fun a => K.box.c (j a))) (hx : V A (fun a => real (x a).val)) :
    V A (fun a => real (f.get (j a) (x a)).val) :=
  f.graph.comp (B:=A) (r:=fun a => (j a,x a)) (hj.pairing hx)

def pad (f : Raw K) : Raw K where
  get j x := f.get j (row Z 0 x)
  graph := f.code (j:=Prod.fst) (x:=fun a => row Z 0 a.2) (V.fst K.box (Re Z))
    (vrow (x:=fun a : J × R M => a.2.val) (V.snd K.box (Re Z)) (Num.const 0))

def Valid (a : Base L) (F : Family L K) (f : Raw K) :=
  ∀ j b, b ∈ M → mass (fun x => deg M (f.get j x).val ∈ b) =
    mass (fun x => out a F j x ∈ b)

def Margins (f g : Raw K) :=
  ∀ j (p : R M → Prop), D (Re Z) p → (∀ x y, deg M x.val = deg M y.val → (p x ↔ p y)) →
    mass (fun x => p (f.get j x)) = mass (fun y => p (g.get j y))

theorem saturated_code {p : R M → Prop} (h : D (Re Z) p)
    (e : ∀ x y, deg M x.val = deg M y.val → (p x ↔ p y)) :
    ∃ b ∈ M, ∀ x : R M, deg M x.val ∈ b ↔ p x := by
  have k := (V.fst (degrees Z) (Re Z)).eq (V.degree (x:=Prod.snd) (V.snd (degrees Z) (Re Z)))
  have d := h.comp (B:=(degrees Z).prod (Re Z)) (r:=Prod.snd) (V.snd _ _)
  have t : D (degrees Z) p :=
    (D.some (Re Z) (k.and d)).congr (fun x => ⟨by rintro ⟨y,e',hy⟩; exact (e x y e').mpr hy,
      fun hx => ⟨x,rfl,hx⟩⟩)
  exact t

theorem valid_margins {a : Base L} {F : Family L K} {f g : Raw K}
    (hf : Valid a F f) (hg : Valid a F g) : Margins f g := by
  intro j p h e
  obtain ⟨b,hb,m⟩ := saturated_code h e
  exact (mass_ext fun _ => (m _).symm).trans
    (((hf j b hb).trans (hg j b hb).symm).trans (mass_ext fun _ => m _))

end IU223.Alt
