import IU11121CutSum
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
open IU11121.Extension (Controls)

theorem weight_scale (hb : 0 < B) (hc : 0 < C) :
    Weight (A*C) (B*C) x ↔ Weight A B x := by
  refine forall_congr' fun q => iff_congr Iff.rfl (and_congr_right fun p => ?_)
  obtain ⟨a,b,_,bp,rfl⟩ := read_pos p
  change RatLT _ (frac a b) (frac (A*C) (B*C)) ↔ RatLT _ (frac a b) (frac A B)
  rw [frac_lt bp (times_pos hb hc),frac_lt bp hb,← mul_assoc,mul_right_comm A C b,times_iff hc]

theorem weight_mono (hab : A ≤ B) (hc : 0 < C) (wa : Weight A C x) (wb : Weight B C y) :
    V.sub x y := by
  intro q m
  obtain ⟨p,l⟩ := (wa q).mp m
  refine (wb _).mpr ⟨p,?_⟩
  obtain ⟨a,b,_,bp,rfl⟩ := read_pos p
  exact (frac_lt (A := a) (C := B) bp hc).mpr
    (((frac_lt (A := a) (C := A) bp hc).mp l).trans_le (mul_le_mul_of_nonneg_right hab bp.le))

theorem space_pos (fin : FiniteSet V j) (sp : Space V j x) : 0 < number V x := by
  have em : V.Map V.empty V.empty V.two := ⟨fun z h => (V.laws.empty_spec z h).elim,
    fun z h => (V.laws.empty_spec z h).elim⟩
  obtain ⟨r,m,_⟩ := pad (V := V) (finite_zero V j).1 em
  exact (number_pos (finite_space fin sp)).mpr ⟨r,(sp r).mpr m⟩

theorem refine_count (sp : Space V j x) (ax : V.sub e x)
    (uv : V.sub u v) (vj : FiniteSubset V.toSets v j) (diff : Diff V.toSets v u w)
    (c : Controls V x e u) (ta : Table V u e a) (tb : Table V v e b)
    (extra : Space V w d) : number V b = number V a * number V d := by
  obtain ⟨p,hp⟩ := V.cartesian a d
  have eq := refine_equiv sp ax uv vj.1 diff c ta tb extra hp
  have fa := table_small (fin_sub vj.2 uv) ta
  have fd := finite_space (fin_sub vj.2 (show V.sub w v from fun i h => ((diff i).mp h).1)) extra
  exact ((number_eq (table_small vj.2 tb) (finite_prod fa fd hp)).mp eq).trans (prod_count fa fd hp)

theorem controls_space (V : ZFCModel.{0}) (x u : V.obj) : Controls V x x u :=
  fun _ _ a b _ => iff_of_true a b

theorem refine_weight {l m : V.obj} (sp : Space V j x) (ax : V.sub e x) (uv : V.sub u v)
    (vj : FiniteSubset V.toSets v j) (c : Controls V x e u) (ta : Table V u e a)
    (tb : Table V v e b) (su : Space V u l) (sv : Space V v m) :
    Weight (number V b) (number V m) t ↔ Weight (number V a) (number V l) t := by
  obtain ⟨w,diff⟩ := difference V.laws v u
  obtain ⟨d,extra⟩ := V.map_space w V.two
  have uj : V.sub u j := join_sub (V := V) uv vj.1
  have fw := fin_sub vj.2 (show V.sub w v from fun i h => ((diff i).mp h).1)
  have t1 := full_table sp uj su
  have t2 := full_table sp vj.1 sv
  rw [refine_count sp ax uv vj diff c ta tb extra,
    refine_count sp (fun _ h => h) uv vj diff (controls_space V x u) t1 t2 extra]
  exact weight_scale (space_pos (fin_sub vj.2 uv) su) (space_pos fw extra)

def Score (V : ZFCModel.{0}) (j x e t : V.obj) :=
  ∃ u a l, FiniteSubset V.toSets u j ∧ Controls V x e u ∧ Table V u e a ∧ Space V u l ∧
    Weight (number V a) (number V l) t

theorem read_score (sp : Space V j x) (ax : V.sub e x) (h : Score V j x e t)
    (vj : FiniteSubset V.toSets v j) (c : Controls V x e v) (tb : Table V v e b) (sv : Space V v d) :
    Weight (number V b) (number V d) t := by
  obtain ⟨u,a,l,uj,cu,ta,su,w⟩ := h
  obtain ⟨z,zj,uz,vz⟩ := finite_join uj vj
  obtain ⟨m,tm⟩ := tabulate V z e
  obtain ⟨n,sn⟩ := V.map_space z V.two
  exact (refine_weight sp ax vz zj c tb tm sv sn).mp
    ((refine_weight sp ax uz zj cu ta tm su sn).mpr w)

end
end IU11121.ProductSpace

