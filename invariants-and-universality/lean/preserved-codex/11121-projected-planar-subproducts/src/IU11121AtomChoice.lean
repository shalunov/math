import IU11121CountNull
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

open IU11121.Forcing IU11121.Extension
theorem standard_singleton (bi : BorelI V.toSets i b)
    (std : Standard V.toSets i b y c) (hz : V.mem z y) :
    V.mem (V.singleton z) c := by
  obtain ⟨_,_,a,f,_,sub,mf,hf,_,ev⟩ := std
  refine (ev _).mpr ⟨_,singleton_event bi (sub _ (mf.2 _ hz).1),?_⟩
  intro u
  rw [singleton_iff V.laws,singleton_iff V.laws]
  exact ⟨fun e => e.symm ▸ (show V.mem z y ∧ V.app f z = V.app f z from ⟨hz,rfl⟩),
    fun h => hf _ _ h.1 hz h.2⟩

def Heavy (V : ZFCModel.{0}) (Q e x z : V.obj) :=
  ∃ ν a, V.atPair Q x ν ∧ (∀ t, V.mem t a ↔ t = z) ∧ ¬ V.atPair ν a e

theorem heavy_iff (bi : BorelI V.toSets i b)
    (std : Standard V.toSets i b y c) (ker : Kernel V.toSets i b y c Q)
    (hx : V.mem x i) (hz : V.mem z y) :
    Heavy V Q V.empty x z ↔ V.app (V.app Q x) (V.singleton z) ≠ V.empty := by
  obtain ⟨_,m⟩ := ker.1
  have test := null_iff (ker.2.1 x hx) (standard_singleton bi std hz)
  constructor
  · rintro ⟨ν,a,hν,ha,n⟩
    have eq := V.laws.ext a (V.singleton z) fun u => (ha u).trans (singleton_iff V.laws _ _).symm
    rw [← map_at m hν,eq] at n
    exact mt test.mpr n
  exact fun n => ⟨_,_,(m.2 _ hx).2,singleton_iff V.laws _,mt test.mp n⟩

/-- An internal selector, with an arbitrary value when the fibre is
diffuse. No measurability of the selector is needed for a total graph. -/
theorem select_atom (bi : BorelI V.toSets i b)
    (std : Standard V.toSets i b y c) (ker : Kernel V.toSets i b y c Q) :
    ∃ f, V.Map f i y ∧ ∀ x, V.mem x i → HasAtom V.toSets y (V.app Q x) →
      V.app (V.app Q x) (V.singleton (V.app f x)) ≠ V.empty := by
  obtain ⟨R,hR⟩ := V.relate i y (push Q (push V.empty (V.env y))) (fun s =>
    (∃ z, V.mem z (s 4) ∧ Heavy V (s 2) (s 3) (s 0) z) →
      Heavy V (s 2) (s 3) (s 0) (s 1)) (by unfold Heavy; int16410)
  obtain ⟨w,hw⟩ := inhabited_of_ne (V := V) std.1
  obtain ⟨f,mf,ev⟩ := select hR (by
    intro x _
    by_cases h : ∃ z, V.mem z y ∧ Heavy V Q V.empty x z
    · obtain ⟨z,m,l⟩ := h
      exact ⟨z,m,fun _ => l⟩
    exact ⟨w,hw,fun t => (h t).elim⟩)
  refine ⟨f,mf,?_⟩
  rintro x hx ⟨z,hz,high⟩
  exact (heavy_iff bi std ker hx (mf.2 x hx).1).mp
    (ev _ hx ⟨z,hz,(heavy_iff bi std ker hx hz).mpr high⟩)

theorem patch_map (ms : V.sub s i) (mk : V.Map r s i)
    (sm : Sampler V.toSets i b l y c Q w e t) (mf : V.Map f i y) :
    ∃ g, V.Map g i y ∧
      (∀ x, V.mem x s → V.app g x = V.app t (V.ordered x (V.app r x))) ∧
      ∀ x, V.mem x i → ¬ V.mem x s → V.app g x = V.app f x := by
  obtain ⟨R,hR⟩ := V.relate i y (push s (push r (push t (V.env f))))
    (fun z => (V.mem (z 0) (z 2) → ∃ a d, V.atPair (z 3) (z 0) a ∧
      d = V.ordered (z 0) a ∧ V.atPair (z 4) d (z 1)) ∧
      (¬ V.mem (z 0) (z 2) → V.atPair (z 5) (z 0) (z 1))) (by sets16410)
  obtain ⟨g,mg,ev⟩ := select hR (by
    intro x hx
    by_cases h : V.mem x s
    · have u := sm.2.1.1.2 _ ((prod_mem sm.1.1).mpr ⟨ms _ h,(mk.2 _ h).1⟩)
      exact ⟨_,u.1,fun _ => ⟨_,_,(mk.2 _ h).2,rfl,u.2⟩,fun n => (n h).elim⟩
    exact ⟨_,(mf.2 _ hx).1,fun m => (h m).elim,fun _ => (mf.2 _ hx).2⟩)
  refine ⟨g,mg,?_,fun x hx n => (map_at mf ((ev x hx).2 n)).symm⟩
  intro x hx
  obtain ⟨a,_,hr,rfl,hh⟩ := (ev x (ms _ hx)).1 hx
  change V.atPair r x a at hr
  rw [map_at mk hr]
  exact (map_at sm.2.1.1 hh).symm

end
end IU11121.Spectra
