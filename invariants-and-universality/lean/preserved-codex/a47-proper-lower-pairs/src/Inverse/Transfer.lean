import Inverse.Game
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {D₀ : N M → Real M} {h : Fn M}
variable {F L : Real M → M.obj} {H : M.obj}

/-- A single internal play covers the entire countable union of
intersections. Each open is given effectively at X. The selection
of small levels and of all interleaved cutoffs uses only X'. -/
theorem play_of_table (u : Computes (bit X) h) (d : Table D₀ h)
    (z : cheapRows D₀) (b : TLe (jump X) Y) :
    ∃ p, Computes (bit Y) p ∧ responseBits p = bit Y ∧ LegalPlay (S 1) (ev 1) p ∧
      ∀ Z, ¬passesRows D₀ Z → Trapped p Z := by
  obtain ⟨f,c,e⟩ := selectCells u d z
  obtain ⟨a,s,t⟩ := chooseTimes u d c
  have l := parcelPC (Computes.trans (le_jump _) u) c s
  exact ⟨_,bansPC (Computes.trans b l),bans_bits _ _,parcel_legal d e t Y,
    fun _ => parcel_trap d t s.1 Y⟩

theorem passes_at (g : Escapes M H (S 1) (ev 1) f) (l : Computes (bit Y) f)
    (u : Computes (bit X) h) (d : Table D₀ h) (z : cheapRows D₀) (b : TLe (jump X) Y) :
    ∃ Z, Member M H Y Z ∧ passesRows D₀ Z := by
  obtain ⟨p,v,r,w,t⟩ := play_of_table u d z b
  have q := computeRunII l v
  have a := g (graphOf p) (graphOf (runII f p))
  rw [v.1.graph.fun_eq,q.1.graph.fun_eq] at a
  apply Classical.byContradiction
  intro j
  apply a (playsII l.1 v.1)
  refine ⟨w,fun Z e => t Z ?_⟩
  unfold Member at e
  rw [escape_degree l v r] at e
  exact fun k => j ⟨Z,e,k⟩

/-- The bound precedes the table and the lower oracle. The selected
representative of the actual label can depend on the whole table. -/
theorem passes_cone (ad : AD M) (f : DegreeMap F) (h : translated F P) :
    ∃ c, ∀ Y, TLe c Y → ∀ X, TLe (jump X) Y →
      ∀ D₀ t, Computes (bit X) t → Table D₀ t → cheapRows D₀ →
        ∃ Z, F Y = degree (join P Z) ∧ passesRows D₀ Z := by
  obtain ⟨D,d⟩ := rootGraph f P
  rcases decide_ad ad D (S 1) (ev 1) with ⟨s,u,v⟩|⟨s,u,v⟩
  · exact (noCover h d (Program.three_quarters M) (block_gives_cover u v)).elim
  refine ⟨code s,fun Y p X b D₀ t q l z => ?_⟩
  obtain ⟨Z,e,a⟩ := passes_at v (codeRead u p) q l z b
  exact ⟨Z,(d _ _).mp e,a⟩

def avoids (J : Real M → M.obj) (P Y : Real M) :=
  ∀ D₀ t, Computes (bit (jump Y)) t → Table D₀ t → cheapRows D₀ →
    ∃ Z, J Y = degree (join P Z) ∧ passesRows D₀ Z

theorem actual_transfer (ad : AD M) (f : MapsDegrees M H) (v : doubleBound L)
    (h : translated (pull M H) P) :
    OnCone (avoids (composed M H L) P) := by
  obtain ⟨c,p⟩ := passes_cone ad (pull_degree f) h
  obtain ⟨b,t⟩ := v
  refine ⟨join b c,fun Y y D₀ l q d z => ?_⟩
  obtain ⟨U,e,w⟩ := t Y ((join_l _ _).trans y)
  unfold composed
  rw [e]
  exact p U ((((join_r b c).trans y).trans (le_jump _)).trans ((le_jump _).trans w))
    (jump Y) w D₀ l q d z

/-- It is enough to transfer one representative when testing the
upper degree. This step does not assert that each individual tape in
the class passes an arbitrary nonequivariant test. -/
theorem actual_upper {J : Real M → M.obj} (a : avoids J P Y) (p : TLe P Y)
    (l : J Y = degree (join P R)) (u : Computes (bit (jump Y)) h)
    (d : Table D₀ h) (z : cheapRows D₀) :
    ∃ Z, degree (join Y Z) = degree (join Y R) ∧ passesRows D₀ Z := by
  obtain ⟨Z,e,w⟩ := a _ _ u d z
  obtain ⟨b,c⟩ := (degree_eq _ _).mp (e.symm.trans l)
  exact ⟨Z,(degree_eq _ _).mpr ⟨join_le (join_l _ _)
    (((join_r _ _).trans b).trans (join_le (p.trans (join_l _ _)) (join_r _ _))),
    join_le (join_l _ _)
    (((join_r _ _).trans c).trans (join_le (p.trans (join_l _ _)) (join_r _ _)))⟩,w⟩

end Inverse
