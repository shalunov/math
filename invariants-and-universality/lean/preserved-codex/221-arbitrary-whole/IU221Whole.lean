import IU221Independence
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}


/-- Open sets in the product basis on I-indexed arrays. -/
def ProductOpen (I e : M.obj) (B : Real M) :=
  ∀ j r, ArrayOpen I e B j r →
    ∃ n, ∀ s, IU222FO.Rows M I s → Near M I e r s n → ArrayOpen I e B j s

/-- At each precision j, the increasing union of the cylinder events at
all depths has probability at most 2⁻ʲ. The level count includes all
unused bits, so a cylinder always has its independent product weight. -/
def FairBound (I e : M.obj) (B : Real M) :=
  ∀ j n : N M,
    stretch (size (fun x => ArrayStage I e B j n (sample I e x)) n) j ≤ pow n

def TypicalFair (I e : M.obj) (P : M.obj → Prop) :=
  ∃ B : Real M, SitesOnly I e B ∧ ProductOpen I e B ∧ FairBound I e B ∧
    ∀ r, IU222FO.Rows M I r → ¬(∀ j, ArrayOpen I e B j r) → P r

def TypicalCategory (I e : M.obj) (P : M.obj → Prop) :=
  ∃ B : Real M, SitesOnly I e B ∧ ProductOpen I e B ∧ ProductDense I e B ∧
    ∀ r, IU222FO.Rows M I r → (∀ j, ArrayOpen I e B j r) → P r

theorem stage_iff {B : Real M} (s : SitesOnly I e B) (j n : N M) (x : Real M) :
    ArrayStage I e B j n (sample I e x) ↔ stage B j n x :=
  ⟨fun ⟨_,t,g⟩ => s j n _ x (same_of_sample t n) g,fun g => ⟨x,rfl,g⟩⟩

theorem fair_iff {B : Real M} (s : SitesOnly I e B) :
    FairBound I e B ↔ Small B := by
  rw [small_iff]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro n
  rw [show (fun x => ArrayStage I e B j n (sample I e x)) = stage B j n from
    funext (fun x => propext (stage_iff s j n x))]
  rfl

theorem open_iff {B : Real M} (s : SitesOnly I e B) (j : N M) (x : Real M) :
    ArrayOpen I e B j (sample I e x) ↔ OpenAt B j x :=
  (exists_congr (fun n => stage_iff s j n x)).trans (covered _ _ _).symm

theorem from_fair (h : Numbered M I e) {P : M.obj → Prop}
    (q : ConullOn (fun x => P (sample I e x))) : TypicalFair I e P := by
  obtain ⟨E,g,u⟩ := q
  obtain ⟨B,s,v,l⟩ := fair_sites I e g
  refine ⟨B,s,fun _ _ => array_open h s,(fair_iff s).mpr v,fun r hr ok => ?_⟩
  obtain ⟨x,rfl⟩ := sample_onto h hr
  obtain ⟨y,t,p⟩ := l x (fun z => ok (fun j => (open_iff s _ _).mpr (z j)))
  rw [← t]; exact u _ p

theorem from_category (h : Numbered M I e) {P : M.obj → Prop}
    (q : ResidualOn (fun x => P (sample I e x))) : TypicalCategory I e P := by
  obtain ⟨E,g,u⟩ := q
  obtain ⟨B,s,v,l⟩ := category_sites I e g
  refine ⟨B,s,fun _ _ => array_open h s,product_dense h v,fun r hr ok => ?_⟩
  obtain ⟨x,rfl⟩ := sample_onto h hr
  obtain ⟨y,t,p⟩ := l x (fun j => (open_iff s _ _).mp (ok j))
  rw [← t]; exact u _ p

/-- Equality is between entire blocks of the original partition.
The retained input is a restriction of the actual joined degree graph. -/
def Agrees (M : Model.{u}) (I a F H G r : M.obj) :=
  read M F (draw M I a r) = read M G (retain M H (draw M I a r))

def Head (M : Model.{u}) (I a Y F : M.obj) (T : (M.obj → Prop) → Prop) :=
  ∃ H G : M.obj, M.sub H I ∧ FiniteIn M H ∧ Into M H Y G ∧ T (Agrees M I a F H G)

theorem head_fair (h : Numbered M I e) (t : Factors I e a Y F ConullOn) :
    Head M I a Y F (TypicalFair I e) := by
  obtain ⟨H,G,u,l,g,E,d,q⟩ := t
  refine ⟨H,G,u,l,g,from_fair h ⟨E,d,fun x hx => ?_⟩⟩
  exact (q x hx).trans (congrArg (read M G) (restrict_degrees u a e x).symm)

theorem head_category (h : Numbered M I e) (t : Factors I e a Y F ResidualOn) :
    Head M I a Y F (TypicalCategory I e) := by
  obtain ⟨H,G,u,l,g,E,d,q⟩ := t
  refine ⟨H,G,u,l,g,from_category h ⟨E,d,fun x hx => ?_⟩⟩
  exact (q x hx).trans (congrArg (read M G) (restrict_degrees u a e x).symm)

/-- Least-Supports.tex, lines 220–246. An arbitrary model, its own AD,
an internal list with any injective numbering, and no regularity
assumption on either the partition or the quotient-valued graph. -/
theorem ls_cor_rhead (M : Model.{u}) (ad : AD M)
    (I e : M.obj) (h : Numbered M I e) (a : M.obj) (baseRows : IU222FO.Rows M I a)
    (Y : M.obj) (p : Partition M Y) (F : M.obj) (f : Into M I Y F) :
    Head M I a Y F (TypicalFair I e) ∧ Head M I a Y F (TypicalCategory I e) := by
  obtain ⟨r,s⟩ := paired_heads M ad I e h a Y F baseRows p f
  exact ⟨head_fair h r,head_category h s⟩

def Printed (M : Model.{u}) :=
  ∀ (I : M.obj), CountableIn M I → ∀ e, Numbered M I e →
    ∀ a, IU222FO.Rows M I a → ∀ Y, Partition M Y → ∀ F, Into M I Y F →
      Head M I a Y F (TypicalFair I e) ∧ Head M I a Y F (TypicalCategory I e)

theorem printed_221 (M : Model.{u}) (ad : RawAD M) : Printed M :=
  fun I _ e h a r Y p F f => ls_cor_rhead M ((raw_ad_iff M).mp ad) I e h a r Y p F f

theorem countable_iff (M : Model.{u}) (I : M.obj) :
    CountableIn M I ↔ ∃ e, Numbered M I e := Iff.rfl

end IU221FO
