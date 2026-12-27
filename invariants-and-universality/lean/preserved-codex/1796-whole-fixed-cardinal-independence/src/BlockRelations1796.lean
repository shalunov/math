import BlockCloseness1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {T U P W d b x y z w a c : M.obj}

abbrev NearRows (M : ZFCModel.{0}) (T U d x y : M.obj) :=
  Close M M.omega M.K T U d x y

theorem near_weaken (h : NearRows M T U b x y) (s : M.sub d b) : NearRows M T U d x y := by
  refine ⟨fun n k v hn hk hv u => h.1 n k v hn hk hv (s _ u),?_⟩
  intro n k E r p A hn hk e f g a
  obtain ⟨S,j,z⟩ := h.2 _ _ _ _ _ _ hn hk e f g a
  exact ⟨S,j.smaller s,z⟩

theorem near_same {A : M.obj} (h : M.Map x W A) : NearRows M T U d x x := by
  have t (i j k) : AgreeAt M x x i j k := fun _ _ _ _ _ _ p q =>
    (map_at h p).symm.trans (map_at h q)
  exact ⟨fun _ _ _ _ _ _ _ => t _ _ _,fun _ _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨_,fits_empty _ _ _,fun _ _ _ _ => t _ _ _⟩⟩

theorem near_swap (h : NearRows M T U d x y) : NearRows M T U d y x := by
  have s {n v k} (a : AgreeAt M x y n v k) : AgreeAt M y x n v k :=
    fun _ _ _ _ u t p q => (a _ _ _ _ u t q p).symm
  refine ⟨fun _ _ _ hn hk hv h' => s (h.1 _ _ _ hn hk hv h'),?_⟩
  intro n k E r p A hn hk e f g a
  obtain ⟨S,j,z⟩ := h.2 _ _ _ _ _ _ hn hk e f g a
  exact ⟨S,j,fun _ _ v i => s (z _ _ v i)⟩

theorem combine_rows (l : Blocks M T U P W) (db : DoubleRoom M d b)
    (h : NearRows M T U b x y) (g : NearRows M T U b z w)
    (step : ∀ n v k, M.mem (site M n v k) W →
      AgreeAt M x y n v k → AgreeAt M z w n v k → AgreeAt M a c n v k) :
    NearRows M T U d a c := by
  constructor
  · intro n k v hn hk hv nd
    exact step _ _ _ (l.hit hn hv hk)
      (h.1 _ _ _ hn hk hv (db.1 _ nd)) (g.1 _ _ _ hn hk hv (db.1 _ nd))
  intro n k E r p A hn hk e f q t
  obtain ⟨S,j,u⟩ := h.2 _ _ _ _ _ _ hn hk e f q t
  obtain ⟨R,m,v⟩ := g.2 _ _ _ _ _ _ hn hk e f q t
  refine ⟨_,j.combine m db,?_⟩
  intro i o io no
  have k' := (pair_domain (l.row hn e f).1.1 io).2
  exact step _ _ _ (l.hit hn k' hk)
    (u _ _ io (fun s => no ((pair_union _ _ _ _).mpr (.inl s))))
    (v _ _ io (fun s => no ((pair_union _ _ _ _).mpr (.inr s))))

theorem separate_rows (l : Blocks M T U P W) {A : M.obj}
    (m : M.Map x W A) (n : M.Map y W A) (e : x ≠ y) :
    ∃ d, M.mem d M.omega ∧ ¬NearRows M T U d x y := by
  apply byContradiction
  intro h
  apply e
  apply map_unique m n
  intro i hi
  obtain ⟨r,j,hr,hj,rfl⟩ := (l.sites _).mp hi
  obtain ⟨v,k,hv,hk,rfl⟩ := (l.probes _).mp hj
  have q := M.laws.infinity.1.2 r hr
  have z : NearRows M T U (M.succ r) x y := byContradiction fun t => h ⟨_,q,t⟩
  exact (agree_at m n (l.hit hr hv hk)).mp
    (z.1 _ _ _ hr hk hv ((M.mem_succ _ _).mpr (.inr rfl)))

end IU1796.Lower
