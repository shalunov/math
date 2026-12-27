import IU13B1ColumnCut

/-! Decode actual lists of pairs, labels, and membership bits of the full
extension, and compare a cut bank with its *same* final real cell by cell.
Quantifiers over digits range over the internal omega. -/
namespace IU16410.ZFCModel.Columns13B1
open IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M E F : ZFCModel.{u}}
variable {a P L N A Q : M.obj} {G : M.obj → Prop}

def evaluated (g : Inclusion M F) (G : M.obj → Prop) (N a : M.obj) (Z : F.obj) :=
  output F (g.j a) (g.j M.omegaOne) F.omega Z ∧
  ∀ b, M.mem b a → ∀ i, M.mem i M.omegaOne → ∀ n, M.mem n M.omega →
    (F.mem (g.j n) (row F Z (g.j b) (g.j i)) ↔
      read M G (M.app N b) (M.ordered i n))

/-- Decode raw names in a model containing the full filter. The name N
is an internal list of relations ((i,n),p). -/
theorem final_output (g : Inclusion M F) (hN : M.Map N M.omegaTwo A)
    (hg : Meets M P L G) (H : F.obj)
    (filt : ∀ p, M.mem p P → (F.mem (g.j p) H ↔ G p)) :
    ∃ Z, evaluated g G N M.omegaTwo Z := by
  obtain ⟨I,hI⟩ := M.cartesian M.omegaOne M.omega
  obtain ⟨T,hT⟩ := M.cartesian M.omegaTwo I
  obtain ⟨R,r⟩ := M.relate T P (M.env N)
    (fun s => ∃ b j v, s 0 = M.ordered b j ∧ M.atPair (s 2) b v ∧ M.atPair v j (s 1))
    (by int16410)
  obtain ⟨Z,z,t⟩ := decode F (g.j M.omegaTwo) (g.j M.omegaOne)
    (g.j M.omega) (g.j R) H (g.j P)
  rw [g.natural] at z
  refine ⟨Z,z,?_⟩
  intro b hb i hi n hn
  have mem := (hT _).mpr ⟨b,_,hb,(hI _).mpr ⟨i,n,hi,hn,rfl⟩,rfl⟩
  have iff (p) (hp : M.mem p P) :
      M.atPair R (M.ordered b (M.ordered i n)) p ↔
        M.atPair (M.app N b) (M.ordered i n) p := by
    rw [r.2 _ _ mem hp]
    constructor
    · rintro ⟨c,j,v,w,x,y⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) w
      change M.atPair N b v at x
      rw [map_at hN x]
      exact y
    · intro u
      exact ⟨_,_,_,rfl,(hN.2 _ hb).2,u⟩
  unfold row
  rw [t _ ((g.mem _ _).mpr hb) _ ((g.mem _ _).mpr hi) _ ((g.mem _ _).mpr hn)]
  unfold cell
  rw [← g.ordered,← g.ordered]
  constructor
  · rintro ⟨q,hq,d,k⟩
    obtain ⟨p,hp,rfl⟩ := (g.members _ _).mp hq
    exact ⟨p,(filt p hp).mp d,(iff p hp).mp ((g.graph _ _ _).mp k)⟩
  · rintro ⟨p,hp,d⟩
    have l := hg.inside _ hp
    exact ⟨_,(g.mem _ _).mpr l,(filt p l).mpr hp,(g.graph _ _ _).mpr ((iff p l).mpr d)⟩

theorem lift_real (j : Inclusion E F) {x : E.obj} (h : E.mem x (E.power E.omega)) :
    F.mem (j.j x) (F.power F.omega) := by
  apply (F.laws.power_spec _ _).mpr
  intro n hn
  obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hn
  rw [← j.natural]
  exact (j.mem _ _).mpr ((E.laws.power_spec _ _).mp h _ hi)

theorem compare {W : E.obj} {Z : F.obj}
    (g : Inclusion M F) (e : Inclusion M E) (j : Inclusion E F)
    (same : ∀ x, j.j (e.j x) = g.j x)
    (hW : evaluated e G N a W) (hZ : evaluated g G N M.omegaTwo Z)
    (ha : M.mem a M.omegaTwo) (b i) (hb : M.mem b a) (hi : M.mem i M.omegaOne) :
    j.j (row E W (e.j b) (e.j i)) = row F Z (g.j b) (g.j i) := by
  have hb' := M.laws.omegaTwo_spec.1.1.1 _ ha _ hb
  have w := lift_real j (row_real hW.1 ((e.mem _ _).mpr hb) ((e.mem _ _).mpr hi))
  have z := row_real hZ.1 ((g.mem _ _).mpr hb') ((g.mem _ _).mpr hi)
  apply F.laws.ext
  intro t
  by_cases ht : F.mem t F.omega
  · rw [← g.natural] at ht
    obtain ⟨n,hn,rfl⟩ := (g.members _ _).mp ht
    apply Iff.trans _ (hZ.2 b hb' i hi n hn).symm
    rw [← same n,j.mem]
    exact hW.2 b hb i hi n hn
  · exact ⟨fun h => (ht ((F.laws.power_spec _ _).mp w _ h)).elim,
      fun h => (ht ((F.laws.power_spec _ _).mp z _ h)).elim⟩

end IU16410.ZFCModel.Columns13B1
