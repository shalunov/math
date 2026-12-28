import IU13BStreamContinuous

namespace IU13B.ModelBT.Wadge.Rank.Successor
open IU16410 IU16410.ZFCModel IU11121.Forcing Line.Lz Line.Dyad
open IU13B2.Dyadic IU13B1.Large
variable {M E : ZFCModel.{0}} {P V T X p q x y i j A B α β : M.obj} {G : Set M.obj}
set_option maxHeartbeats 1600000

variable {r s k l n u v w a b c h H K Z : M.obj}

def TailSet (M : ZFCModel.{0}) (o c r j K : M.obj) :=
  ∀ x, M.mem x K ↔ M.mem x c ∧ Coherent M o c r j x

theorem tail_set (M : ZFCModel.{0}) (r j : M.obj) : ∃ K, TailSet M M.omega (C M) r j K :=
  M.cut (C M) (push M.omega (push (C M) (push r (M.env j))))
    (fun v => Coherent M (v 1) (v 2) (v 3) (v 4) (v 0)) (by apply dCoherent)

/-- The closed piece is precisely the printed uniform tail test. -/
theorem closed (s : Stream M r) (e : TailSet M M.omega (C M) r j K)
    (top : ∀ U, M.mem U T ↔ CantorOpen M U) : Closed M (C M) T K := by
  obtain ⟨U,h⟩ := M.cut (C M) (M.env K) (fun v => ¬M.mem (v 0) (v 1)) (by int16410)
  change ∀ x, M.mem x U ↔ real M x ∧ ¬M.mem x K at h
  refine ⟨fun _ k => ((e _).mp k).1,U,(top U).mpr ⟨fun _ u => ((h _).mp u).1,?_⟩,h⟩
  intro x hx
  obtain ⟨u,z⟩ := (h _).mp hx
  apply Classical.byContradiction
  intro no
  apply z
  refine (e _).mpr ⟨u,?_⟩
  intro n l hn hl a b v w nv lw
  obtain ⟨k,hk,p⟩ := s n hn
  obtain ⟨t,ht,q⟩ := s l hl
  obtain ⟨m,hm,f,g⟩ := upper hk ht
  apply Classical.byContradiction
  intro bad
  apply no
  refine ⟨m,hm,?_⟩
  intro y hy d
  refine (h _).mpr ⟨hy,fun c => bad ?_⟩
  exact ((e _).mp c).2 n l hn hl a b v w (term_local p nv (fun i hi => d i (f _ hi)))
    (term_local q lw (fun i hi => d i (g _ hi)))

theorem uniform (s : Stream M r) (a : M.mem j M.omega)
    (e : TailSet M M.omega (C M) r j K) (m : ExtensionMap M M.omega (C M) r j H)
    (hx : M.mem x K) : FixedFrom M M.omega (C M) r j x (M.app H x) := by
  obtain ⟨h,g⟩ := (e _).mp hx
  intro n hn b v nv i hi
  have u := M.omega_ord.1 _ hn _ hi
  obtain ⟨l,t,hl,y,q⟩ := sample a u
  obtain ⟨k,hk,z⟩ := s _ hl
  obtain ⟨w,f,_⟩ := term_total z hk x
  rw [m.2 _ _ (m.1.2 _ h).2,and_iff_right u,evaluate s t hl f]
  by_cases d : M.mem l n
  · have r : ¬ M.mem n l := fun c => not_self M _ (M.omega_ord.2.1 _ hn _ d _ c)
    exact (g l n hl hn q r w v f nv i y).symm
  exact g n l hn hl b d v w nv f i hi

end IU13B.ModelBT.Wadge.Rank.Successor
