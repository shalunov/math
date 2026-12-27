import J223Scope

/- The public donor is packaged independently. Abstract over exactly
its two universal declarations so the client can bind both by name in
one import. Vanishes in IU222Inner is definitionally the quantified
Thin expression here. -/
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Path
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}

def SectionSource : Prop :=
  ∀ M : Model.{u}, AD M → Sections M

def SampleSource : Prop :=
  ∀ {M : Model.{u}} {I e : M.obj}, AD M → IU221FO.Numbered M I e →
    ∀ {P : M.obj → Prop}, IU821FO.Region M (fun x => P (IU221FO.sample I e x)) →
      (Null M I P ↔ ∀ k, IU821FO.Thin (fun x => P (IU221FO.sample I e x)) k)

theorem tape_source (transport : SampleSource.{u}) (ad : AD M) :
    TapeLaw M := by
  intro P p
  exact transport ad (I:=M.omega) (e:=ident M) (id_emb M) (P:=P) p

theorem bind_readers (sections : SectionSource.{u}) (transport : SampleSource.{u})
    (ad : AD M) (zero : ZeroOne M) (c : CountableIn M I) (q : CountableIn M J)
    {S₀ : M.obj} (f : Family M I J H) (s : Supports M I J a H S₀) :
    Conclusion M I J a H S₀ :=
  from_readers ad (sections M ad) (tape_source transport ad) zero c q f s

theorem bind_inputs (sections : SectionSource.{u}) (transport : SampleSource.{u})
    (ad : AD M) (zero : ZeroOne M) (sl : FiniteSlices M)
    (c : CountableIn M I) (q : CountableIn M J)
    (capture : ¬ FiniteIn M I → CaptureFor M I) (a : M.obj) (f : Family M I J H) :
    ∃ S₀, Supports M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧ Conclusion M I J a H S₀ :=
  from_inputs ad (sections M ad) (tape_source transport ad) zero sl c q capture a f

end IU223FO.Path
