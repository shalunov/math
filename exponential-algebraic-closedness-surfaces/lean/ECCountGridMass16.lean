module
public import ECCountHolomorphicTube16
public import ECCountPhaseDensity16
@[expose] public section
noncomputable section
open scoped ENNReal
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Normal14
variable {d:ℕ}
def gridCenter (m:ℕ)(a:Row d):Space d:=fun i=>(a i:ℝ)/m
def gridPixel (m:ℕ)(a:Row d):Set (Space d):=univ.pi (fun i=>Ico ((a i:ℝ)/m) (((a i:ℝ)+1)/m))
def pixelUnion (m:ℕ)(s:Finset (Row d)):=⋃a∈s,gridPixel m a

theorem grid_pixel_mass {m:ℕ}(mp:0<m)(a:Row d):
    volume (gridPixel m a)=ENNReal.ofReal ((1/(m:ℝ))^d):=by
  have pos:0<(m:ℝ):=by exact_mod_cast mp
  rw [gridPixel,volume_pi_pi]
  simp_rw [Real.volume_Ico,add_div,add_sub_cancel_left]
  rw [ENNReal.ofReal_pow (by positivity : 0≤1/(m:ℝ))]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem pixel_separate {m:ℕ}(mp:0<m){a b:Row d}(neq:a≠b):Disjoint (gridPixel m a) (gridPixel m b):=by
  apply Set.disjoint_left.mpr;intro w wa wb
  apply neq;funext i
  obtain ⟨a₁,a₂⟩:=wa i (mem_univ _);obtain ⟨b₁,b₂⟩:=wb i (mem_univ _)
  have pos:0<(m:ℝ):=by exact_mod_cast mp
  have lt₁:(a i:ℝ)<(b i:ℝ)+1:=(div_lt_div_iff_of_pos_right pos).mp (a₁.trans_lt b₂)
  have lt₂:(b i:ℝ)<(a i:ℝ)+1:=(div_lt_div_iff_of_pos_right pos).mp (b₁.trans_lt a₂)
  have h₁:a i<b i+1:=by exact_mod_cast lt₁
  have h₂:b i<a i+1:=by exact_mod_cast lt₂
  omega

theorem grid_total_mass {m:ℕ}(mp:0<m)(s:Finset (Row d)):
    volume (pixelUnion m s)=(s.card:ℝ≥0∞)*ENNReal.ofReal ((1/(m:ℝ))^d):=by
  rw [pixelUnion,measure_biUnion_finset (fun _ _ _ _ ab=>pixel_separate mp ab)
    (fun a _=>MeasurableSet.pi (to_countable _) fun i _=>measurableSet_Ico)]
  simp [grid_pixel_mass mp]

theorem pixel_near {m:ℕ}(mp:0<m){a:Row d}{w:Space d}(hw:w∈gridPixel m a):
    dist w (gridCenter m a)≤1/(m:ℝ):=by
  have pos:0<(m:ℝ):=by exact_mod_cast mp
  apply (dist_pi_le_iff (by positivity)).mpr;intro i
  obtain ⟨h₁,h₂⟩:=hw i (mem_univ _)
  rw [Real.dist_eq,gridCenter,abs_of_nonneg (sub_nonneg.mpr h₁)]
  rw [add_div] at h₂;linarith

theorem uniform_grid_mass {D K m:ℕ}(dp:0<D)(kp:0<K)(big:2*D≤m)(s:Finset (Row d))
    (occ:(m/D)^d≤K*s.card):
    ENNReal.ofReal (1/((2*(D:ℝ))^d*K))≤volume (pixelUnion m s):=by
  have mp:0<m:=by omega
  have dpos:0<(D:ℝ):=by exact_mod_cast dp
  have kpos:0<(K:ℝ):=by exact_mod_cast kp
  have mpos:0<(m:ℝ):=by exact_mod_cast mp
  have div_pos:0<m/D:=Nat.div_pos (by omega) dp
  have decomp:=Nat.mod_add_div m D
  have rem:=Nat.mod_lt m dp
  have bd:m≤(2*D)*(m/D):=by nlinarith [Nat.mul_le_mul_left D (show 1≤m/D by omega)]
  have bd':(m:ℝ)≤(2*(D:ℝ))*(m/D:ℕ):=by exact_mod_cast bd
  have pbd:=pow_le_pow_left₀ (le_of_lt mpos) bd' d
  have oc':((m/D:ℕ):ℝ)^d≤(K:ℝ)*s.card:=by exact_mod_cast occ
  rw [mul_pow] at pbd
  have restrict: (m:ℝ)^d≤(2*(D:ℝ))^d*((K:ℝ)*s.card):=pbd.trans (by gcongr)
  rw [grid_total_mass mp,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_pow,one_pow,mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [restrict]
end EAC.ResultI.Phase15
end

