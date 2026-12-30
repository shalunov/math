import FirstJump.Internal.Shifted.ChartCode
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


variable {F : Real M → M.obj} {f : Fn M}

theorem name_unique (p : Coordinates B) (q : Coordinates X)
    (v : Names B c) (u : Names X c) : B = X := by
  obtain ⟨r,a,rfl,h⟩ := v
  obtain ⟨s,z,e,t⟩ := u
  obtain ⟨rfl,rfl⟩ := Listing.Lottery.join_inj e
  apply Real.by_mem
  intro i
  rw [←bit_one,←bit_one,valid_read p h,valid_read q t]

def Common (b B m : Real M) :=
  Minimum (K b (Names B)) m ∧
    AE (fun t => Regular B t ∧ RandomMinimum (present b B t) m)

theorem common (p : Coordinates B) (b : Real M) : ∃ m, Common b B m := by
  have h : ∃ c, Names B c := ⟨_,canonical_name p b⟩
  have v : ClosedCode (join b B) (Names B) := closed_names (scans_of_le (join_r _ _))
  obtain ⟨m,z,t⟩ := simultaneous (join_l _ _) v h
  refine ⟨m,z,((regular_ae p).both t).mono fun r y =>
    ⟨y.1,y.2 _ (join_l _ _) ?_ (fun _ u => reads_shift p y.1 u)⟩⟩
  exact closed_names (name_scans p (canonical_name p r) (join_r _ _))

theorem cube_common (p : Brackets f) (_c : Rounding.Cube f) (b : Real M) :
    ∃ m, Common b (record f) m :=
  common (coordinates p) b

/-- Both output degrees are joined with the other presentation tape. -/
def ShiftEq (F : Real M → M.obj) (b B t s : Real M) :=
  ∀ r v, F (present b B t) = degree r → F (present b B s) = degree v →
    degree (join r s) = degree (join v t)

theorem joined_shift (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (u : OnCone (Raises F)) :
    OnCone (fun b => ∀ B, Coordinates B →
      AE (fun t => AE (fun s => ShiftEq F b B t s))) := by
  obtain ⟨d,g⟩ := fair_adjoining ad dc f u
  refine ⟨d,fun b h B p => ?_⟩
  have y (s) : AdjoinsAE F (present b B s) := g _ (h.trans (join_l _ _))
  have a : BiRegion M (fun s t => Adjoins F (present b B s) t) :=
    fun s t => adjoinsD f (presentD b B s) t
  have e := ae_swap ad a (AE.mono (regular_ae p) fun s _ => y s)
  apply ((regular_ae p).both e).mono
  intro t ht
  apply ((regular_ae p).both ((y t).both ht.2)).mono
  intro s hs r v k l
  exact (hs.2.1 _ k).symm.trans
    ((f.2.2 _ _ (joined_presentations p ht.1 hs.1 b)).trans (hs.2.2 _ l))

theorem shifted_minimum (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (u : OnCone (Raises F)) :
    OnCone (fun b => ∀ B, Coordinates B → ∃ m, Common b B m ∧
      AE (fun t => (Regular B t ∧ RandomMinimum (present b B t) m) ∧
        AE (fun s => (Regular B s ∧ RandomMinimum (present b B s) m) ∧
          ShiftEq F b B t s))) := by
  obtain ⟨d,v⟩ := joined_shift ad dc f u
  refine ⟨d,fun b h B p => ?_⟩
  obtain ⟨m,g⟩ := common p b
  exact ⟨m,g,g.2.both ((v b h B p).mono fun _ q => g.2.both q)⟩

theorem shifted_minimum_graph (ad : AD M) (dc : DC M) {H : M.obj}
    (f : MapsDegrees M H) (u : OnCone (Raises (pull M H))) :
    OnCone (fun b => ∀ B, Coordinates B → ∃ m, Common b B m ∧
      AE (fun t => (Regular B t ∧ RandomMinimum (present b B t) m) ∧
        AE (fun s => (Regular B s ∧ RandomMinimum (present b B s) m) ∧
          ShiftEq (pull M H) b B t s))) :=
  shifted_minimum ad dc (pull_degree f) u

end FirstJump.Internal.Shifted
