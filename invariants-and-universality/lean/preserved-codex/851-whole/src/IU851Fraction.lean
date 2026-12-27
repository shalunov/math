import IU851Cardinal
import IU845CutAdd
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

abbrev Rat845 (M : Model.{u}) := IU845.Fr (basis M)
theorem num_lt (x y : N M) : num x < num y ↔ x < y := Iff.rfl
theorem num_pos {n : N M} (h : n ≠ 0) : 0 < num n := by
  rw [←num_zero M, num_lt]
  exact (zle _).resolve_left (Ne.symm h)
def denom (n : N M) (h : n ≠ 0) : IU845.Den (basis M) := ⟨num n,num_pos h⟩
def rat (n d : N M) (h : d ≠ 0) : Rat845 M := Localization.mk (num n) (denom d h)

theorem rat_code (n d : N M) (h : d ≠ 0) :
    IU845.Code (M.ordered n.v d.v) (rat n d h) :=
  ⟨num n,denom d h,(op845 _ _ _).mpr rfl,rfl⟩

theorem as_ratio (x : Rat845 M) : ∃ n d : N M, ∃ h : d ≠ 0, x = rat n d h := by
  obtain ⟨_,a,d,_,rfl⟩ := IU845.codeEx x
  have h : out d.val ≠ 0 := by
    intro e
    have h := IU845.Fr.pos d
    change 0 < num (out d.val) at h
    rw [e,num_zero] at h
    exact lt_irrefl _ h
  exact ⟨out a,out d.val,h,rfl⟩

theorem rat_lt (n d k e : N M) (h : d ≠ 0) (g : e ≠ 0) :
    rat n d h < rat k e g ↔ times M n e < times M k d := by
  rw [←num_lt, num_mul, num_mul]
  exact IU845.Fr.lt

theorem rat_lt_add (n d a b c e : N M) (h : d ≠ 0) (u : b ≠ 0) (v : e ≠ 0) :
    rat n d h < rat a b u + rat c e v ↔
      times M n (times M b e) < times M d (plus (times M a e) (times M c b)) := by
  rw [←num_lt, num_mul, num_mul, num_mul, num_add, num_mul, num_mul]
  unfold rat
  rw [Localization.add_mk,IU845.Fr.lt]
  change num n * (num b * num e) < (num b * num c + num e * num a) * num d ↔ _
  rw [mul_comm (num b) (num c),mul_comm (num e) (num a),add_comm,mul_comm _ (num d)]

theorem frac_parts {p : M.obj} (h : IU845.Frac M.omega p) :
    ∃ i j : N M, p = M.ordered i.v j.v ∧ i < j := by
  obtain ⟨i,j,a,b,l,o⟩ := h
  exact ⟨⟨i,a⟩,⟨j,b⟩,(op845 _ _ _).mp o,l⟩

theorem frac_lt (i j : N M) : IU845.Frac M.omega (M.ordered i.v j.v) ↔ i < j := by
  constructor
  · intro h
    obtain ⟨a,b,e,l⟩ := frac_parts h
    obtain ⟨s,t⟩ := op_inj (M:=M) e
    rwa [N.ext s,N.ext t]
  · exact fun l => ⟨_,_,i.ok,j.ok,l,(op845 _ _ _).mpr rfl⟩

theorem nz {a b : N M} (l : a < b) : b ≠ 0 := fun e => lt0 a (e ▸ l)

theorem full_good (M : Model.{u}) : IU845.Good (basis M) (full M) := by
  refine ⟨fun _ h => (one845 M _).mp h,fun p f => ?_⟩
  obtain ⟨x,c⟩ := IU845.codeFrac (basis M) f
  obtain ⟨y,l,t⟩ := IU845.Fr.mid (c.frac.mp f)
  obtain ⟨q,d⟩ := IU845.codeEx y
  exact iff_of_true ((one845 M _).mpr f) ⟨q,(one845 M _).mpr (d.frac.mpr t),(c.less d).mpr l⟩

theorem swap_empty (x : M.obj) : IU845.EmptySet (swap M x) ↔ x = M.empty := by
  constructor
  · intro h
    apply swap_inj.mp
    exact (empty_eq h).trans (swap_zero _).symm
  · rintro rfl
    rw [swap_zero]
    exact M.empty_spec

theorem encode_value {x : M.obj} (u : UnitValue M x) :
    IU845.Good (basis M) (swap M x) := by
  have valid := valid_not_full u
  by_cases o : x = M.one
  · rw [o,swap_one]; exact full_good M
  rw [show swap M x = x by simp [swap,o,valid]]
  rcases u with rfl|e|⟨typed',down,up,_⟩
  · exact empty_cut M
  · exact (o e).elim
  have iff' (i j : N M) : Below M x i j ↔ M.mem (M.ordered i.v j.v) x := by
    simp [Below,o,Sets.atPair]
  have ok : ∀ p, M.mem p x → IU845.Frac M.omega p := by
    intro p h
    obtain ⟨i,j,rfl,l⟩ := typed' p h
    exact (frac_lt i j).mpr l
  refine ⟨ok,?_⟩
  intro p f
  obtain ⟨i,j,rfl,l⟩ := frac_parts f
  constructor
  · intro h
    obtain ⟨k,e,a,t⟩ := up i j ((iff' i j).mpr h)
    have b := (iff' k e).mp a
    have ne := nz ((frac_lt k e).mp (ok _ b))
    exact ⟨_,b,((rat_code i j (nz l)).less (rat_code k e ne)).mpr
      ((rat_lt _ _ _ _ _ _).mpr t)⟩
  rintro ⟨q,h,g⟩
  obtain ⟨k,e,rfl,r⟩ := typed' q h
  have t := ((rat_code i j (nz l)).less (rat_code k e (nz r))).mp g
  exact (iff' i j).mp (down i j k e (nz l) (nz r) ((rat_lt _ _ _ _ _ _).mp t) ((iff' k e).mpr h))

end IU851.Join
