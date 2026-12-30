import FirstJump.Internal.Shifted.Rectangles
import FirstJump.Internal.Shifted.Canonical
import FirstJump.Majorants.InternalCoding
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open RR.Internal.Chart RR.Internal.Consumer Computes
variable {B b X Y r s t a c m : Real M} {n v k₀ : N M}


open FirstJump.Majorants.Internal (Member memberR pair_join seed_join major_open family_closed Conclusion)
variable {E : Real M} {F : Real M → M.obj}
variable {f β C τ μ : Real M → Real M} {d : N M}

/-- A.4.3's closed chart family, as a binary relation on the base
and the strict record in the same model. -/
def sectionAt (E b B : Real M) := Member E lev (join b B)

theorem sectionD (E : Real M) : BiRegion M (sectionAt E) :=
  fun u v => memberR E (lev_in M) (u.join v)

theorem bracket_family (l : sectionAt E b B) :
    Majorants.Internal.Family E lev b (bracketTable B) ∧
    Chart.record (bracketTable B) = B := by
  unfold sectionAt Majorants.Internal.Member at l
  rw [pair_join,seed_join] at l
  obtain ⟨a,z,w⟩ := l
  have e := Real.ext w
  rw [←e]
  obtain ⟨p,q,k⟩ := brackets_recovered z.valid z.cube
  refine ⟨family_closed E lev b _ p q ?_,k⟩
  intro n
  refine ⟨b,_,z,fun _ _ => rfl,?_⟩
  rw [k]
  exact fun _ _ => id

theorem section_coordinates (E b B : Real M) (l : sectionAt E b B) : Coordinates B := by
  obtain ⟨q,d⟩ := bracket_family l
  exact d ▸ coordinates q.valid

theorem Codes.sections (e : Codes E) (ad : AD M) (b : Real M) :
    ∃ B, sectionAt E b B := by
  obtain ⟨g,h⟩ := (major_open ad (lev_in M) e.trim).2.2.1 b
  obtain ⟨a,rfl⟩ := h.valid.inside.repr
  refine ⟨Chart.record (val M a),?_⟩
  unfold sectionAt Majorants.Internal.Member
  rw [pair_join,seed_join]
  exact ⟨a,h,rfl⟩

def tables (C : Real M → Real M) (x : Real M) := bracketTable (C x)

structure Selection (F : Real M → M.obj) (E : Real M) (d : N M)
    (f β C τ μ : Real M → Real M) : Prop where
  events : Codes E
  params : Parameters F (sectionAt E) d f β C τ μ
  chart : ∀ x, Chart.record (tables C x) = C x
  family : ∀ x, Majorants.Internal.Family E lev (β x) (tables C x)
  analytic : ∀ x, Conclusion E lev (β x) (tables C x)
  internal : Majorants.Internal.L2.Graph (tables C)
  continuous : Majorants.Internal.L2.Continuous (tables C)
  grid : Coding.Internal.Majorant (Majorants.Internal.L2.grid (tables C) (chartRow d))

theorem Codes.selection (e : Codes E) (ad : AD M)
    (p : Parameters F (sectionAt E) d f β C τ μ) : Selection F E d f β C τ μ := by
  have h (x : Real M) := bracket_family (p.decode x).2.1
  have j (x : Real M) : Majorants.Internal.Family E lev (β x) (tables C x) := (h x).1
  have a (x : Real M) : Chart.record (tables C x) = C x := (h x).2
  have g : Majorants.Internal.L2.Graph (tables C) := by
    intro Γ A x l
    exact bracketTableD (x:=fun z => C (x z)) (p.charts.graph l)
  have t : Majorants.Internal.L2.Continuous (tables C) := by
    intro y l
    obtain ⟨k,w⟩ := p.continuous y l
    refine ⟨k,fun x v => ?_⟩
    rw [a,a]
    exact (w x (fun i q => (v i q).symm)).2
  exact ⟨e,p,a,j,fun x => (major_open ad (lev_in M) e.trim).2.2.2 _ _ (j x),g,t,
    Majorants.Internal.L2.grid_majorant ad g t (chartRow_in d) (lev_chartRow d) j⟩

theorem select_majorants (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (u : OnCone (Raises F)) (c : Minima.Internal.Cofinal (Minima.Internal.At F ForMinimum)) :
    ∃ E d v β C τ μ, Selection F E d v β C τ μ := by
  obtain ⟨E,e⟩ := codes_exist M
  obtain ⟨d,v,β,C,τ,μ,h⟩ := select_transfer ad dc f u c
    (sectionD E) (section_coordinates E) (e.sections ad)
  exact ⟨E,d,v,β,C,τ,μ,e.selection ad h⟩

theorem select_majorants_graph (ad : AD M) (dc : DC M) {H : M.obj}
    (f : MapsDegrees M H) (u : OnCone (Raises (pull M H)))
    (c : Minima.Internal.Cofinal (Minima.Internal.At (pull M H) ForMinimum)) :
    ∃ E d v β C τ μ, Selection (pull M H) E d v β C τ μ :=
  select_majorants ad dc (pull_degree f) u c

theorem Selection.matches (h : Selection F E d f β C τ μ) (x : Real M) {u : Real M}
    (q : Row (β x) (C x) (μ x) r (lo d) (conditioned (hi d) s)) :
    Majorants.Internal.Event E (β x) (C x) (chartRow d (S n)) (join (μ x) u) s ↔
      level (join (present (β x) (C x) (conditioned (hi d) s)) (μ x)) (hi (lo d)) n u := by
  rw [←h.chart x] at q ⊢
  exact h.events.matches (h.family x).valid q

theorem Selection.clock (h : Selection F E d f β C τ μ) :
    Coding.Internal.Clock (Coding.Internal.plan (Majorants.Internal.L2.grid (tables C) (chartRow d))) :=
  (Coding.Internal.coding h.grid).1

theorem Selection.degree (h : Selection F E d f β C τ μ) :
    ∃ b : Real M, ∀ x, TLe b x → ∀ R,
      IU823FO.degree (Coding.Internal.v
        (Coding.Internal.plan (Majorants.Internal.L2.grid (tables C) (chartRow d))) x R) =
      IU823FO.degree (join x R) :=
  (Coding.Internal.coding h.grid).2.1

end FirstJump.Internal.Shifted
