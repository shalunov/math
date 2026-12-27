import IU11122WindowComplement

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable {δ α β : V.obj}

theorem large_missed_slice (pr : Probability V.toSets S c η)
    (mn : V.mem n V.omega) (mal : V.Map α V.omega c)
    (axis : ∀ i, V.mem i V.omega → ∀ z,
      V.mem z (V.app α i) ↔ V.mem z S ∧ ActiveTag V q H l z i)
    (mt : V.mem t c) (mu : V.mem u c) (mw : V.mem w c)
    (read : ∀ z, V.mem z u ↔ SectionTest V q H f l z y) (hm : 0 < M)
    (hit : V.mem (frac 1 M) (V.app η t)) (sm : Small V η u (M+M).val)
    (miss : Misses V f α n y t w) : V.mem (frac 1 (M+M)) (V.app η w) := by
  by_contra no
  obtain ⟨i,d,mi,md,cap,dif⟩ := split_events pr.1 mt mu
  have sub : V.sub d w := by
    intro z mz
    obtain ⟨zt,nu⟩ := (dif _).mp mz
    refine (miss z).mpr ⟨zt,?_⟩
    intro j a b mj ea eb ya zb
    have jo := V.omega_ord.1 _ mn _ mj
    rw [← map_at mal eb] at zb
    exact nu ((read z).mpr ⟨j,jo,((axis j jo z).mp zb).2,_,ea,ya⟩)
  exact small_cup pr mi md (pieces_union cap dif) hm
    (small_lower pr mi mu (fun _ m => ((cap _).mp m).2) sm) (small_lower pr md mw sub no) hit

/-- The section comparison for the actual countable union of query
rectangles. The witness prefix is selected using increasing continuity. -/
theorem section_barrier (rc : Rays V S c) (book : OpenBook V S c J H)
    (rq : RecipeQueries V J I T q) (pr : Probability V.toSets S c η)
    (pb : Probability V.toSets Y δ ν) (alg : Algebra V j Y δ)
    (mf : V.Map f V.omega δ) (tab : SectionTable V S δ q H f X W)
    (pa : Positive V.toSets δ ν a) (ph : Positive V.toSets c η h)
    (full : ∀ z, V.mem z h → ∀ n, V.mem n V.omega →
      Stronger V.toSets ν a (V.app W (V.ordered n z)))
    (small : ∀ y, V.mem y a → ∀ l : N V, 0 < l → ∃ u, V.mem u c ∧ Small V η u l.val ∧
      ∀ z, V.mem z u ↔ SectionTest V q H f l.val z y) : False := by
  obtain ⟨m,hm,hmass⟩ := (nonempty_reciprocal_iff (pr.2.2.1 _ ph.1)).mp ph.2
  obtain ⟨k,hk,kmass⟩ := (nonempty_reciprocal_iff (pb.2.2.1 _ pa.1)).mp pa.2
  let l := m+m
  let d := k*(l+l)
  let r := d+d+k
  have hl : 0 < l := add_pos hm hm
  have hd : 0 < d := mul_pos hk (add_pos hl hl)
  have hr : 0 < r := add_pos (add_pos hd hd) hk
  have kr : k < r := by unfold r; rw [add_comm]; exact plus_incr _ (add_pos hd hd)
  have cut := pb.2.2.1 _ pa.1
  have hit : V.mem (frac (idx V (V.app ν a) r) r) (V.app ν a) := by
    rcases below_grid cut hr with eq|yes
    · have lo := below_max cut hr (A:=1) (cut.2.2 _ _ (positive N.one_pos hr)
        kmass ((frac_lt hr hk).mpr (by simpa only [one_mul] using kr)))
      rw [eq] at lo
      exact (N.one_pos.not_ge lo).elim
    exact yes
  obtain ⟨L,bd,fin⟩ := finite_alphabet (V.refl_bound V.omega)
  have en : Enumerated V L := onto_of_small bd ⟨_,(fin _).mpr (finite_zero V _)⟩
  have sh : V.sub h S := (V.laws.power_spec _ _).mp (pr.1.1 _ ph.1)
  obtain ⟨n,t,mn,mt,large,window⟩ := uniform_window (b:=δ) (μ:=ν) (a:=a) (f:=f) (n:=l.val)
    (r:=frac (idx V (V.app ν a) r) r) rc book rq pr ph.1 hmass en fin (by
      intro z mz
      have me := (tab.2.1.2 _ ((tab.1 _).mpr ⟨_,_,l.num,sh _ mz,rfl⟩)).1
      exact (full_section_iff alg pb mf pa.1 fin me (tab.2.2 _ l.num _ (sh _ mz))).mp
        (full _ mz _ l.num) _ hit)
  obtain ⟨α,mal,axis⟩ := active_axis rc book rq l.val
  refine finite_section_contrast pr pb mal mf mn mt pa.1 hl hk kmass ?_ ?_
  · intro z mz w mw miss
    exact missed_window pb pa.1 mn mal axis hd hr (plus_incr _ hk)
      ((V.laws.power_spec _ _).mp (pr.1.1 _ mt) _ mz) (window _ mz) mw miss
  intro y my w mw miss
  obtain ⟨u,mu,sm,read⟩ := small _ my l hl
  exact large_missed_slice pr mn mal axis mt mu mw read hm large sm miss

end
end IU11122
