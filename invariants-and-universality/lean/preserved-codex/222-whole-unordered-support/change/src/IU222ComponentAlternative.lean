import IU222UniformSeparation
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


variable {T L : N M → Real M → N M} {f g : Fn M} {a z : N M} {W : Stream M}

def Separated (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (L : N M → Real M → N M) (g : Fn M) :=
  ∃ a, DiffuseComponent k f G E n T b d L a ∧
    ∀ s, AE M (fun r => (∃ i, i < n ∧ L i r = a) ∧ Wide k f G E n T b d L a g s r)

theorem alternative (ad : AD M) (o : Obstruction x n G C E)
    (h : Chart k f) (l : n ≤ pow k) (t : Indices M T)
    (v : 0 < d) (y : Chart d g) (e : Labeling G E n b d L) :
    Straight k f G E n T b d L ∨ Separated k f G E n T b d L g := by
  obtain ⟨j,_,_,m⟩ := e.cover
  by_cases u : ∀ a, a < j → ∃ W, StreamD M W ∧ Anchor k f G E n T b d L a W
  · exact .inl (straighten ad o h l t v y e m u)
  obtain ⟨a,q⟩ := not_forall.mp u
  obtain ⟨p,z⟩ := not_imp.mp q
  have D₀ : DiffuseComponent k f G E n T b d L a := fun W c A => z ⟨W,c,A⟩
  refine .inr ⟨a,D₀,fun s => ?_⟩
  exact (m.both (escape_all ad h t e.fixed.1 D₀ s)).imp
    fun _ q => ⟨q.1.1 a p,wide h t e.fixed.1 y q.2⟩

variable {U V₀ : N M → Real M → N M} {p₀ : Fn M}

def Outcome (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n d : N M)
    (T U V₀ : N M → Real M → N M) (g p : Fn M) :=
  let J := slots T U V₀
  (Straight k f G E n J 0 d T ∨ Separated k f G E n J 0 d T g) ∧
  (Straight k f G E n J 0 (twice d) U ∨ Separated k f G E n J 0 (twice d) U p) ∧
  (Straight k f G E n J d (twice d) V₀ ∨ Separated k f G E n J d (twice d) V₀ p)

theorem Triple.outcome (t : Triple G E n d T U V₀) (ad : AD M)
    (o : Obstruction x n G C E) (h : Chart k f) (l : n ≤ pow k)
    (a : Chart d g) (y : Chart (twice d) p₀) :
    Outcome k f G E n d T U V₀ g p₀ := by
  have v : 0 < twice d := tll t.positive (leP _ _)
  exact ⟨alternative ad o h l t.indices t.positive a t.single,
    alternative ad o h l t.indices v y t.double,
    alternative ad o h l t.indices v y t.stagger⟩

end Directions
end IU222FO.Decode
